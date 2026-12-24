/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Topology.Covering.Pi
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Instances.AddCircle.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral linear automorphisms of a torus

Let $`p > 0` and let $`T^n = \iota \to \operatorname{AddCircle}(p)` be the torus with all periods
equal to $`p`, a smooth manifold modelled on the product {name}`ModelWithCorners.pi` of copies
of {lean}`modelWithCornersSelf ℝ ℝ`, whose tangent space at every point is $`\iota \to \mathbb{R}`.
An invertible integer matrix
$`A \in \operatorname{GL}(\iota, \mathbb{Z})` acts on $`T^n` by

$`(A \cdot x)(i) = \sum_j A(i, j) \cdot x(j)`

({forward}`AddCircle.generalLinearGroup_smul_apply`), each $`A i j \cdot x j` being integer
multiplication in the circle: it is the map {name}`Matrix.smulVecHom` applied to $`A` and
$`\operatorname{AddCircle}(p)` induced by the integer matrix $`A`
({forward}`AddCircle.generalLinearGroup_smul_eq_smulVecHom`). This is an action of the group
$`\operatorname{GL}(\iota, \mathbb{Z})` by additive maps
({forward}`AddCircle.instDistribMulActionGeneralLinearGroup`), and each $`A` acts by smooth maps
({forward}`AddCircle.instContMDiffConstSMulGeneralLinearGroup`). So $`x \mapsto A \cdot x` is a
diffeomorphism of the torus, with inverse $`x \mapsto A^{-1} \cdot x`
({name}`Diffeomorph.constSmul`), and the cotangent bundle $`T\cdot T^n` inherits the
cotangent-lifted action
({name (scope := "TauCeti.Geometry.Manifold.Diffeomorph.Cotangent")}`TauCeti.CotangentBundle.instMulAction`).

The covering map $`(\iota \to \mathbb{R}) \to T^n`, $`t \mapsto ([t i])_i`, is a covering map
({forward}`AddCircle.isCoveringMap_coe_pi`). For a torus $`\prod_i \operatorname{AddCircle}(p(i))`
with arbitrary positive periods, the covering map $`t \mapsto ([t i])_i` is a smooth local
diffeomorphism ({forward}`AddCircle.isLocalDiffeomorph_coe_pi`) and has derivative the identity of
$`\iota \to \mathbb{R}` at every point ({forward}`AddCircle.hasMFDerivAt_coe_pi`). The covering map
of $`T^n` also intertwines the action of $`A` on the torus with multiplication of real vectors by
the matrix $`A` ({forward}`AddCircle.generalLinearGroup_smul_coe_pi`). Hence the derivative of
$`x \mapsto A \cdot x` at every point is the matrix $`A`, acting on $`\iota \to \mathbb{R}`
({forward}`AddCircle.mfderiv_generalLinearGroup_smul_apply`). Choosing a basis of the period lattice
of a torus is choosing such an $`A`: these maps are the changes of angle coordinates of action–angle
charts.

For a torus $`\prod_i \operatorname{AddCircle}(p(i))` with arbitrary positive periods, every
translation $`x \mapsto x + a` likewise has derivative the identity of $`\iota \to \mathbb{R}`
({forward}`AddCircle.mfderiv_pi_add_right`), and the linear translation orbit $`s \mapsto x + [s v]`
has velocity $`v` ({forward}`AddCircle.hasMFDerivAt_pi_add_coe_mul`).

## Main results

* {forward}`AddCircle.instDistribMulActionGeneralLinearGroup`: the action of
  $`\operatorname{GL}(\iota, \mathbb{Z})` on $`\iota \to \operatorname{AddCircle}(p)` by additive
  maps.
* {forward}`AddCircle.instContinuousConstSMulGeneralLinearGroup`,
  {forward}`AddCircle.instContMDiffConstSMulGeneralLinearGroup`: it acts by continuous and by smooth
  maps.
* {forward}`AddCircle.continuousMap_eq_smulVecHom`: a continuous map acting by
  $`y \mapsto A \cdot y` is {name}`Matrix.smulVecHom` applied to $`A` and
  $`\operatorname{AddCircle}(p)`.
* {forward}`AddCircle.contMDiff_coe_pi`: the covering map
  $`(\iota \to \mathbb{R}) \to \prod_i \operatorname{AddCircle}(p(i))` is smooth.
* {forward}`AddCircle.hasMFDerivAt_coe_pi`, {forward}`AddCircle.mfderiv_coe_pi`: the covering map
  $`(\iota \to \mathbb{R}) \to \prod_i \operatorname{AddCircle}(p(i))` has derivative the identity.
* {forward}`AddCircle.isCoveringMap_coe_pi`, {forward}`AddCircle.isLocalDiffeomorph_coe_pi`: it is a
  covering map and a local diffeomorphism.
* {forward}`AddCircle.coe_extChartAt_pi_apply`: the extended charts of $`T^n` are local inverses of
  the covering map.
* {forward}`AddCircle.hasMFDerivAt_pi_add_right`, {forward}`AddCircle.mfderiv_pi_add_right`:
  translations of a torus $`\prod_i \operatorname{AddCircle}(p(i))` have derivative the identity.
* {forward}`AddCircle.hasMFDerivAt_pi_add_coe_mul`: the translation orbit $`s \mapsto x + [s v]` has
  velocity $`v`.
* {forward}`AddCircle.hasMFDerivAt_generalLinearGroup_smul`,
  {forward}`AddCircle.mfderiv_generalLinearGroup_smul_apply`: the derivative of
  $`x \mapsto A \cdot x` is the matrix $`A`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (changes of the basis of the period lattice).
-/

public section

noncomputable section

open Function Matrix
open scoped Manifold ContDiff

namespace AddCircle

variable {ι : Type*} [Fintype ι]

/-! ### The covering map -/

section Periods

variable (p : ι → ℝ) [∀ i, Fact (0 < p i)]

/-- The covering map {lean}`(ι → ℝ) → (∀ i, AddCircle (p i))`, $`t \mapsto ([t i])_i`, has
derivative the identity of $`\iota \to \mathbb{R}`, the tangent spaces of the torus being read in
its product charts. -/
theorem hasMFDerivAt_coe_pi (t : ι → ℝ) :
    HasMFDerivAt 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) t (ContinuousLinearMap.id ℝ (ι → ℝ)) :=
  (TauCeti.hasMFDerivAt_pi (M := fun i : ι ↦ AddCircle (p i)) (I := fun _ ↦ 𝓘(ℝ))
    (f := fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) fun i ↦
      (hasMFDerivAt_coe (p i) (t i)).comp t
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasMFDerivAt).congr_mfderiv <| by
    -- The product of the coordinate projections is the identity of `ι → ℝ`.
    ext v i
    rfl

/-- The covering map {lean}`(ι → ℝ) → (∀ i, AddCircle (p i))`, $`t \mapsto ([t i])_i`, has
derivative the identity of $`\iota \to \mathbb{R}`. -/
@[simp]
theorem mfderiv_coe_pi (t : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) t = ContinuousLinearMap.id ℝ (ι → ℝ) :=
  (hasMFDerivAt_coe_pi p t).mfderiv

/-- The covering map {lean}`(ι → ℝ) → (∀ i, AddCircle (p i))`, $`t \mapsto ([t i])_i`, is smooth. -/
theorem contMDiff_coe_pi (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) :=
  contMDiff_pi_iff.2 fun i ↦ (contMDiff_coe (p i) n).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff

/-- The covering map {lean}`(ι → ℝ) → (∀ i, AddCircle (p i))`, $`t \mapsto ([t i])_i`, is a $`C^n`
local diffeomorphism, its derivative being the identity at every point. -/
theorem isLocalDiffeomorph_coe_pi (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) :=
  (TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_coe_pi p ω) le_top fun t ↦
    ⟨ContinuousLinearEquiv.refl ℝ (ι → ℝ), (mfderiv_coe_pi p t).symm⟩).of_le le_top

end Periods

variable (p : ℝ)

section Cover

variable [Fact (0 < p)]

/-- The extended charts of the torus {lean}`ι → AddCircle p` are local lifts to
$`\mathbb{R}^{\iota}`: an extended chart sends each point of its source to angles representing it.
-/
theorem coe_extChartAt_pi_apply (x : ι → AddCircle p) {y : ι → AddCircle p}
    (hy : y ∈ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x).source) :
    (fun j ↦ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x y j : AddCircle p)) = y := by
  have hy' : y ∈ (PartialEquiv.pi fun j ↦ extChartAt 𝓘(ℝ) (x j)).source := by
    rwa [← TauCeti.extChartAt_pi]
  funext j
  rw [TauCeti.extChartAt_pi_apply]
  exact coe_extChartAt_apply _ (hy' j (Set.mem_univ j))

end Cover

omit [Fintype ι] in
/-- The covering map {lean}`(ι → ℝ) → (ι → AddCircle p)`, $`t \mapsto ([t i])_i`, is a covering map.
-/
theorem isCoveringMap_coe_pi [Finite ι] :
    IsCoveringMap fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p) :=
  IsCoveringMap.piMap fun _ ↦ isCoveringMap_coe p

/-! ### Translations -/

section Translation

variable {p : ι → ℝ} [∀ i, Fact (0 < p i)]

/-- Every translation $`x \mapsto x + a` of the torus {lean}`∀ i, AddCircle (p i)` has derivative
the identity of $`\iota \to \mathbb{R}`, the tangent spaces of the torus being read in its product
charts. -/
theorem hasMFDerivAt_pi_add_right (a x : ∀ i, AddCircle (p i)) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (· + a) x (ContinuousLinearMap.id ℝ (ι → ℝ)) := by
  -- Each component is the projection followed by a translation of a circle, whose derivative is
  -- the identity of `ℝ`.
  have h (i : ι) : HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ)
      (fun z : ∀ i, AddCircle (p i) ↦ (z + a) i) x (ContinuousLinearMap.proj i) := by
    have h₁ := ((contMDiff_add_right (I := 𝓘(ℝ)) (n := 1) (a := a i)).mdifferentiableAt
      one_ne_zero (x := x i)).hasMFDerivAt
    refine (h₁.comp x (TauCeti.hasMFDerivAt_apply i x)).congr_mfderiv ?_
    rw [mfderiv_add_right]
    exact ContinuousLinearMap.id_comp _
  exact (TauCeti.hasMFDerivAt_pi h).congr_mfderiv ContinuousLinearMap.pi_proj

/-- Every translation $`x \mapsto x + a` of the torus {lean}`∀ i, AddCircle (p i)` has derivative
the identity of $`\iota \to \mathbb{R}`. -/
@[simp]
theorem mfderiv_pi_add_right (a x : ∀ i, AddCircle (p i)) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (· + a) x = ContinuousLinearMap.id ℝ (ι → ℝ) :=
  (hasMFDerivAt_pi_add_right a x).mfderiv

/-- Through a point {lean}`x` of the torus {lean}`∀ i, AddCircle (p i)`, the linear translation
orbit $`s \mapsto x + [s v]` has velocity {lean}`v` at every time. -/
theorem hasMFDerivAt_pi_add_coe_mul (v : ι → ℝ) (x : ∀ i, AddCircle (p i)) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun s : ℝ ↦ x + fun i ↦ ((s * v i : ℝ) : AddCircle (p i))) s
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  -- Each coordinate moves along its circle with speed `v i`.
  have h (i : ι) : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ)
      (fun s : ℝ ↦ (x + fun i ↦ ((s * v i : ℝ) : AddCircle (p i))) i) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v i)) :=
    hasMFDerivAt_add_coe_comp (hasDerivAt_mul_const (v i)) (x i)
  refine (TauCeti.hasMFDerivAt_pi h).congr_mfderiv ?_
  -- Both sides send `1` to `v`.
  ext i
  exact (one_smul ℝ (v i)).trans (one_smul ℝ (v i)).symm

end Translation

/-! ### The action of $`\operatorname{GL}(\iota, \mathbb{Z})` -/

variable [DecidableEq ι]

/-- An integer matrix $`A` acts on the torus {lean}`ι → AddCircle p` by
$`(A \cdot x)(i) = \sum_j A(i, j) \cdot x(j)`. -/
instance instSMulGeneralLinearGroup : SMul (GL ι ℤ) (ι → AddCircle p) where
  smul A x i := ∑ j, (A : Matrix ι ι ℤ) i j • x j

/-- The {lean}`i`-th coordinate of $`A \cdot x` is {lean}`∑ j, A i j • x j`. -/
@[simp]
theorem generalLinearGroup_smul_apply (A : GL ι ℤ) (x : ι → AddCircle p) (i : ι) :
    (A • x) i = ∑ j, (A : Matrix ι ι ℤ) i j • x j :=
  (rfl)

/-- The invertible integer matrices act on the torus {lean}`ι → AddCircle p` by additive maps, by
matrix multiplication of the coordinates. -/
instance instDistribMulActionGeneralLinearGroup : DistribMulAction (GL ι ℤ) (ι → AddCircle p) where
  one_smul x := funext fun i ↦ by
    simp [generalLinearGroup_smul_apply, Matrix.one_apply, ite_smul]
  mul_smul A B x := funext fun i ↦ by
    simp only [generalLinearGroup_smul_apply, Units.val_mul, Matrix.sum_mul_apply_smul]
  smul_zero A := funext fun i ↦ by simp [generalLinearGroup_smul_apply]
  smul_add A x y := funext fun i ↦ by
    simp only [generalLinearGroup_smul_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The action of an invertible integer matrix {lean}`A` on the torus is the map
{name}`Matrix.smulVecHom` applied to $`A` and $`\operatorname{AddCircle}(p)` induced by the matrix
{lean}`A`. -/
theorem generalLinearGroup_smul_eq_smulVecHom (A : GL ι ℤ) (x : ι → AddCircle p) :
    A • x = (A : Matrix ι ι ℤ).smulVecHom (AddCircle p) x :=
  funext fun i ↦ by rw [generalLinearGroup_smul_apply, smulVecHom_apply]

variable {p} in
/-- A continuous map of the torus acting by $`y \mapsto A \cdot y`, such as a diffeomorphism of the
torus, is the map {name}`Matrix.smulVecHom` applied to $`A` and $`\operatorname{AddCircle}(p)`
induced by the integer matrix {lean}`A`. -/
theorem continuousMap_eq_smulVecHom {A : GL ι ℤ} {f : C(ι → AddCircle p, ι → AddCircle p)}
    (hf : ⇑f = fun y ↦ A • y) :
    f = (ContinuousMap.ofClass ((A : Matrix ι ι ℤ).smulVecHom (AddCircle p))) :=
  ContinuousMap.ext fun y ↦ (congrFun hf y).trans (generalLinearGroup_smul_eq_smulVecHom p A y)

/-- Invertible integer matrices act on the torus {lean}`ι → AddCircle p` by continuous maps, the
maps {name}`Matrix.smulVecHom` applied to $`A` and $`\operatorname{AddCircle}(p)`. -/
instance instContinuousConstSMulGeneralLinearGroup :
    ContinuousConstSMul (GL ι ℤ) (ι → AddCircle p) where
  continuous_const_smul A := ((A : Matrix ι ι ℤ).smulVecHom (AddCircle p)).continuous.congr
    fun x ↦ (generalLinearGroup_smul_eq_smulVecHom p A x).symm

/-- The covering map {lean}`(ι → ℝ) → (ι → AddCircle p)` intertwines the action of an integer matrix
{lean}`A` on the torus with the multiplication of real vectors by {lean}`A`. -/
theorem generalLinearGroup_smul_coe_pi (A : GL ι ℤ) (t : ι → ℝ) :
    A • (fun i ↦ (t i : AddCircle p)) =
      fun i ↦ (((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ) *ᵥ t) i : AddCircle p) := by
  rw [generalLinearGroup_smul_eq_smulVecHom, smulVecHom_coe_pi]

/-! ### Smoothness and derivative -/

variable [Fact (0 < p)]

/-- Integer matrices act on the torus {lean}`ι → AddCircle p` by smooth maps. -/
instance instContMDiffConstSMulGeneralLinearGroup {n : ℕ∞ω} :
    ContMDiffConstSMul (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n (GL ι ℤ) (ι → AddCircle p) where
  contMDiff_const_smul A := contMDiff_pi_iff.2 fun i ↦ by
    simp only [generalLinearGroup_smul_apply]
    exact ContMDiff.sum fun j _ ↦ (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply

/-- The derivative of the action of an integer matrix {lean}`A` on the torus {lean}`ι → AddCircle p`
is, at every point, multiplication of tangent vectors $`v : \iota \to \mathbb{R}` by the matrix
{lean}`A`. -/
theorem hasMFDerivAt_generalLinearGroup_smul (A : GL ι ℤ) (x : ι → AddCircle p) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun y ↦ A • y) x
      (LinearMap.toContinuousLinearMap (Matrix.toLin' ((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ)))) := by
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' ((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ)))
  obtain ⟨t, rfl⟩ : ∃ t : ι → ℝ, (fun i ↦ (t i : AddCircle p)) = x :=
    ⟨fun i ↦ (QuotientAddGroup.mk_surjective (x i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (x i)).choose_spec⟩
  -- The action composed with the covering map is the covering map composed with `L`.
  have hcomp : HasMFDerivAt 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      ((fun y ↦ A • y) ∘ fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) t L := by
    have hfun : ((fun y ↦ A • y) ∘ fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) =
        (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) ∘ L :=
      funext (generalLinearGroup_smul_coe_pi p A)
    rw [hfun]
    exact ((hasMFDerivAt_coe_pi (fun _ ↦ p) (L t)).comp t L.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  have hd : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun y ↦ A • y) (fun i ↦ (t i : AddCircle p)) :=
    ((contMDiff_const_smul A).mdifferentiableAt (n := 1) one_ne_zero)
  have h := mfderiv_comp t hd (hasMFDerivAt_coe_pi (fun _ ↦ p) t).mdifferentiableAt
  rw [hcomp.mfderiv, (hasMFDerivAt_coe_pi (fun _ ↦ p) t).mfderiv] at h
  have h' : mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun y ↦ A • y) (fun i ↦ (t i : AddCircle p)) = L := by
    rw [h]
    exact (ContinuousLinearMap.comp_id _).symm
  exact hd.hasMFDerivAt.congr_mfderiv h'

/-- The derivative of the action of an integer matrix {lean}`A` on the torus sends a tangent vector
$`v : \iota \to \mathbb{R}` to {lean}`(A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ) *ᵥ v`. -/
@[simp]
theorem mfderiv_generalLinearGroup_smul_apply (A : GL ι ℤ) (x : ι → AddCircle p) (v : ι → ℝ) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun y ↦ A • y) x v = (A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ) *ᵥ v := by
  rw [(hasMFDerivAt_generalLinearGroup_smul p A x).mfderiv]
  exact Matrix.mulVecLin_apply _ v

end AddCircle
