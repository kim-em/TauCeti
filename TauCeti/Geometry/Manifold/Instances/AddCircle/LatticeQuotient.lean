/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattice quotients as products of circles of any period

Let $`L` be a full lattice in a finite-dimensional real normed space $`E`, with a
$`\mathbb{Z}`-basis $`b` indexed by $`\iota`. The orbit space $`E / L` of translation by $`L` is a
smooth manifold modelled on $`E` ({name}`AddAction.instIsManifoldQuotient`), and for a period
$`p > 0` the torus $`\iota \to \operatorname{AddCircle}(p)` is a smooth manifold modelled on the
product {name}`ModelWithCorners.pi` of copies of {lean}`modelWithCornersSelf ℝ ℝ`
({name}`TauCeti.instIsManifoldPi`). The circle coordinates of
$`b`, which reduce the real coordinates $`x_i` of $`x` in the basis $`b` modulo one
({name}`Module.Basis.orbitRelQuotientLatticeEquiv`), rescaled to period $`p`, give the map

$`[x] \mapsto ([p x_i]_p)_i`.

This file proves that it is a diffeomorphism of every smoothness class
({forward}`Module.Basis.orbitRelQuotientLatticeDiffeomorph`), with inverse
$`([t_i]_p)_i \mapsto [\sum_i (t_i / p) b_i]`. Both maps lift to linear maps of the real covers,
$`x \mapsto p x` in the coordinates of $`b` and its inverse, so the derivative at every point is
$`p` times the coordinate map of $`b`
({forward}`Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk`). This is the normalization
of the angles $`\theta_i = p x_i`: the coordinate time form $`d\theta_i` of the torus
({name}`TauCeti.torusTimeForm`) pulls back to $`p dx_i`, where $`x_i` is the $`i`-th coordinate in
the basis $`b`
({forward}`Module.Basis.mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply`).

For the standard lattice $`\mathbb{Z}^{\iota}` of $`\iota \to \mathbb{R}`, the $`\mathbb{Z}`-span of
the standard basis {name}`Pi.basisFun`, with that basis, this is the diffeomorphism

$`\mathbb{R}^{\iota} / \mathbb{Z}^{\iota} \simeq (\iota \to \operatorname{AddCircle}(p))`,
$`[x] \mapsto ([p x_i]_p)_i`

({forward}`AddCircle.piOrbitRelQuotientDiffeomorph`). It compares the orbit-space model of the
standard torus, the fibre of the trivializations of families of tori
({name (scope := "TauCeti.Algebra.Module.ZLattice.Family.DiffeomorphProd")}`TauCeti.torusFamilyDiffeomorphProd`),
with the product of circles of period $`p`, for instance the angle torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` with $`p = 2\pi`.

## Main definitions

* {forward}`Module.Basis.orbitRelQuotientLatticeDiffeomorph`: the diffeomorphism
  $`E / L \simeq (\iota \to \operatorname{AddCircle}(p))` of circle coordinates of period $`p`.
* {forward}`AddCircle.piOrbitRelQuotientDiffeomorph`: the diffeomorphism
  $`\mathbb{R}^{\iota} / \mathbb{Z}^{\iota} \simeq (\iota \to \operatorname{AddCircle}(p))`.

## Main results

* {forward}`Module.Basis.orbitRelQuotientLatticeDiffeomorph_apply_mk`,
  {forward}`Module.Basis.orbitRelQuotientLatticeDiffeomorph_symm_apply`: the diffeomorphism and its
  inverse on representatives.
* {forward}`Module.Basis.coe_orbitRelQuotientLatticeDiffeomorph_one`: for $`p = 1` it is the
  homeomorphism {name}`Module.Basis.orbitRelQuotientLatticeEquiv`.
* {forward}`Module.Basis.hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk`,
  {forward}`Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk`: its derivative is $`p`
  times the coordinate map of $`b`.
* {forward}`Module.Basis.mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply`: it pulls
  the coordinate time form $`d\theta_i` back to $`p dx_i`.
* {forward}`AddCircle.piOrbitRelQuotientDiffeomorph_apply_mk`,
  {forward}`AddCircle.piOrbitRelQuotientDiffeomorph_symm_apply`,
  {forward}`AddCircle.mfderiv_piOrbitRelQuotientDiffeomorph_mk`: the same for the standard torus.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (angle coordinates $`\varphi \bmod 2\pi` on the torus
  $`\mathbb{R}^n / \Lambda`).
-/

public section

noncomputable section

open Function Module Set Submodule
open scoped Manifold ContDiff

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι]
  (b : Basis ι ℤ L) (p : ℝ) (n : ℕ∞ω)

/-- The real map $`x \mapsto p x`, read in the coordinates of the real basis of the lattice. -/
private def scaledCoord : E →L[ℝ] ι → ℝ :=
  p • ((b.ofZLatticeBasis ℝ L).equivFunL : E →L[ℝ] ι → ℝ)

private theorem scaledCoord_eq :
    scaledCoord b p = p • ((b.ofZLatticeBasis ℝ L).equivFunL : E →L[ℝ] ι → ℝ) :=
  rfl

private theorem scaledCoord_apply (x : E) (i : ι) :
    scaledCoord b p x i = p * (b.ofZLatticeBasis ℝ L).repr x i := by
  simp [scaledCoord]

/-- The real map $`t \mapsto \sum_i (t_i / p) b_i`, inverse to {name}`scaledCoord`. -/
private def scaledCoordInv : (ι → ℝ) →L[ℝ] E :=
  ((b.ofZLatticeBasis ℝ L).equivFunL.symm : (ι → ℝ) →L[ℝ] E) ∘L (p⁻¹ • ContinuousLinearMap.id ℝ _)

private theorem scaledCoordInv_apply (t : ι → ℝ) :
    scaledCoordInv b p t = (b.ofZLatticeBasis ℝ L).equivFun.symm (p⁻¹ • t) :=
  -- `equivFunL` is `equivFun` with continuity proofs attached.
  (rfl)

variable [Fact (0 < p)]

/-- The circle coordinates of {lean}`b`, rescaled from period one to period {lean}`p`, as an
equivalence. -/
private def circleEquiv : AddAction.orbitRel.Quotient L E ≃ (ι → AddCircle p) :=
  b.orbitRelQuotientLatticeEquiv.toEquiv.trans
    (Equiv.piCongrRight fun _ ↦
      (AddCircle.equivAddCircle (1 : ℝ) p one_ne_zero (Fact.out : 0 < p).ne').toEquiv)

private theorem circleEquiv_mk (x : E) :
    circleEquiv b p (Quotient.mk (AddAction.orbitRel L E) x) =
      fun i ↦ ((scaledCoord b p x i : ℝ) : AddCircle p) := by
  funext i
  -- The coercion of `toEquiv` is that of the homeomorphism by definition, but `ContinuousAddEquiv`
  -- has no `simp` lemma saying so.
  have he : ⇑b.orbitRelQuotientLatticeEquiv.toEquiv = b.orbitRelQuotientLatticeEquiv := rfl
  simp only [circleEquiv, Equiv.trans_apply, he, Equiv.piCongrRight_apply, Pi.map_apply]
  simp [scaledCoord_apply, mul_comm]

/-- The circle coordinates lift, along the orbit projection, to the covering map of the torus
after {name}`scaledCoord`. -/
private theorem circleEquiv_comp_mk :
    circleEquiv b p ∘ Quotient.mk (AddAction.orbitRel L E) =
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) ∘ scaledCoord b p :=
  funext (circleEquiv_mk b p)

private theorem circleEquiv_symm_coe (t : ι → ℝ) :
    (circleEquiv b p).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel L E) (scaledCoordInv b p t) := by
  rw [Equiv.symm_apply_eq, circleEquiv_mk]
  funext i
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  rw [scaledCoord_apply, scaledCoordInv_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp [hp]

/-- *Circle coordinates of period {lean}`p` on a lattice quotient.* For a $`\mathbb{Z}`-basis
{lean}`b` of a full lattice {lean}`L` in {lean}`E` and $`p > 0`, the map
$`[x] \mapsto ([p x_i]_p)_i`, where $`x_i` are the coordinates of $`x` in the basis {lean}`b`, is a
$`C^n` diffeomorphism from the orbit space $`E / L` to the torus {lean}`ι → AddCircle p`. As a map
it is the circle coordinates {name}`Module.Basis.orbitRelQuotientLatticeEquiv` of {lean}`b`,
rescaled from period one to period {lean}`p`. -/
def orbitRelQuotientLatticeDiffeomorph :
    AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(ℝ, E), ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯
      (ι → AddCircle p) where
  toEquiv := circleEquiv b p
  contMDiff_toFun := by
    rw [← (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)).contMDiff_comp_iff
      Quotient.mk_surjective le_rfl]
    convert (AddCircle.contMDiff_coe_pi (fun _ : ι ↦ p) n).comp (scaledCoord b p).contMDiff using 1
    exact circleEquiv_comp_mk b p
  contMDiff_invFun := by
    rw [← (AddCircle.isLocalDiffeomorph_coe_pi (fun _ : ι ↦ p) n).contMDiff_comp_iff
      (Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective) le_rfl]
    convert (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)
      (G := L)).contMDiff.comp (scaledCoordInv b p).contMDiff using 1
    exact funext (circleEquiv_symm_coe b p)

/-- The circle coordinates of period {lean}`p` of the class of {lean}`x` are {lean}`p` times the
coordinates of {lean}`x` in the basis {lean}`b`, reduced modulo {lean}`p`. -/
@[simp]
theorem orbitRelQuotientLatticeDiffeomorph_apply_mk (x : E) (i : ι) :
    b.orbitRelQuotientLatticeDiffeomorph p n (Quotient.mk (AddAction.orbitRel L E) x) i =
      ((p * (b.ofZLatticeBasis ℝ L).repr x i : ℝ) : AddCircle p) := by
  rw [← scaledCoord_apply]
  exact congrFun (circleEquiv_mk b p x) i

/-- The inverse circle coordinates send the angles $`([t_i]_p)_i` to the class of
$`\sum_i (t_i / p) b_i`. -/
@[simp]
theorem orbitRelQuotientLatticeDiffeomorph_symm_apply (t : ι → ℝ) :
    (b.orbitRelQuotientLatticeDiffeomorph p n).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel L E) ((b.ofZLatticeBasis ℝ L).equivFun.symm (p⁻¹ • t)) := by
  rw [← scaledCoordInv_apply]
  exact circleEquiv_symm_coe b p t

/-- For period one the diffeomorphism is the homeomorphism of circle coordinates
{name}`Module.Basis.orbitRelQuotientLatticeEquiv`. -/
theorem coe_orbitRelQuotientLatticeDiffeomorph_one :
    ⇑(b.orbitRelQuotientLatticeDiffeomorph 1 n) = b.orbitRelQuotientLatticeEquiv := by
  funext z
  induction z using Quotient.inductionOn
  funext i
  simp

/-- The circle coordinates of period {lean}`p` have, at every point, the derivative
$`v \mapsto p v_b`, where $`v_b` are the coordinates of $`v` in the basis {lean}`b`. -/
theorem hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk (hn : n ≠ 0) (x : E) :
    HasMFDerivAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (b.orbitRelQuotientLatticeDiffeomorph p n) (Quotient.mk (AddAction.orbitRel L E) x)
      (p • ((b.ofZLatticeBasis ℝ L).equivFunL : E →L[ℝ] ι → ℝ)) := by
  set f := b.orbitRelQuotientLatticeDiffeomorph p n
  -- The composite with the orbit projection, whose derivative is the identity, is the covering
  -- map after the linear map `scaledCoord`, whose derivative is that linear map.
  have hlift : HasMFDerivAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (f ∘ Quotient.mk (AddAction.orbitRel L E)) x (scaledCoord (E := E) b p) := by
    -- As a function, `f` is `circleEquiv b p` by definition.
    rw [show f ∘ Quotient.mk (AddAction.orbitRel L E) = _ from circleEquiv_comp_mk b p]
    exact ((AddCircle.hasMFDerivAt_coe_pi (fun _ : ι ↦ p) (scaledCoord b p x)).comp x
      (scaledCoord b p).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  have hf : MDifferentiableAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) f
      (Quotient.mk (AddAction.orbitRel L E) x) :=
    (f.contMDiff.mdifferentiable hn) _
  -- Since the orbit projection has derivative the identity, the chain rule identifies the
  -- derivative of `f` with that of the lift.
  have hchain := (hf.hasMFDerivAt.comp x (L.hasMFDerivAt_orbitRelQuotient_mk x)).congr_mfderiv
    (ContinuousLinearMap.comp_id _)
  have hderiv := hf.hasMFDerivAt
  rw [hchain.mfderiv.symm.trans hlift.mfderiv, scaledCoord_eq] at hderiv
  exact hderiv

/-- The circle coordinates of period {lean}`p` have, at every point, the derivative
$`v \mapsto p v_b`, where $`v_b` are the coordinates of {lean}`v` in the basis {lean}`b`. -/
@[simp]
theorem mfderiv_orbitRelQuotientLatticeDiffeomorph_mk (hn : n ≠ 0) (x : E) (v : E) (i : ι) :
    mfderiv 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (b.orbitRelQuotientLatticeDiffeomorph p n) (Quotient.mk (AddAction.orbitRel L E) x) v i =
      p * (b.ofZLatticeBasis ℝ L).repr v i := by
  have h := DFunLike.congr_fun
    (b.hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk p n hn x).mfderiv v
  rw [← scaledCoord_eq] at h
  exact (congrFun h i).trans (scaledCoord_apply b p v i)

/-- *Normalization of the angle forms.* The circle coordinates of period {lean}`p` pull the
coordinate time form $`d\theta_i` of the torus {lean}`ι → AddCircle p` back to {lean}`p` times the
{lean}`i`-th coordinate form of the basis {lean}`b`: on a tangent vector {lean}`v` it is $`p v_i`,
where $`v_i` is the {lean}`i`-th coordinate of {lean}`v` in {lean}`b`. -/
theorem mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply (i : ι) (x : E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E) (Quotient.mk (AddAction.orbitRel L E) x)) :
    (TauCeti.SmoothForm.mpullback (b.orbitRelQuotientLatticeDiffeomorph p ∞)
        (b.orbitRelQuotientLatticeDiffeomorph p ∞).contMDiff
        (TauCeti.torusTimeForm (fun _ : ι ↦ p) i)).val
        (Quotient.mk (AddAction.orbitRel L E) x) v =
      p * (b.ofZLatticeBasis ℝ L).repr (v 0) i := by
  rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.torusTimeForm_apply]
  exact b.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk p ∞ (by simp) x (v 0) i

end Module.Basis

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)] (ι : Type*) [Fintype ι] (n : ℕ∞ω)

/-- *The standard torus as a product of circles of period {lean}`p`.* The orbit space
$`\mathbb{R}^{\iota} / \mathbb{Z}^{\iota}` of translation by the standard lattice
$`\mathbb{Z}^{\iota}` = {lean}`span ℤ (range (Pi.basisFun ℝ ι))`, the standard torus of
{name (scope := "TauCeti.Algebra.Module.ZLattice.Family.DiffeomorphProd")}`TauCeti.torusFamilyDiffeomorphProd`,
is $`C^n` diffeomorphic to the torus {lean}`ι → AddCircle p` by $`[x] \mapsto ([p x_i]_p)_i`. These
are the circle coordinates of period {lean}`p` of the standard basis
({name}`Module.Basis.orbitRelQuotientLatticeDiffeomorph`). -/
def piOrbitRelQuotientDiffeomorph :
    AddAction.orbitRel.Quotient (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)
      ≃ₘ^n⟮𝓘(ℝ, ι → ℝ), ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p) :=
  ((Pi.basisFun ℝ ι).restrictScalars ℤ).orbitRelQuotientLatticeDiffeomorph p n

/-- The standard torus is identified with {lean}`ι → AddCircle p` by $`[x] \mapsto ([p x_i]_p)_i`.
-/
@[simp]
theorem piOrbitRelQuotientDiffeomorph_apply_mk (x : ι → ℝ) (i : ι) :
    piOrbitRelQuotientDiffeomorph p ι n
        (Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) x) i =
      ((p * x i : ℝ) : AddCircle p) := by
  simp [piOrbitRelQuotientDiffeomorph, Basis.ofZLatticeBasis_restrictScalars]

/-- The inverse identification sends the angles $`([t_i]_p)_i` to the class of $`p^{-1} t`. -/
@[simp]
theorem piOrbitRelQuotientDiffeomorph_symm_apply (t : ι → ℝ) :
    (piOrbitRelQuotientDiffeomorph p ι n).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) (p⁻¹ • t) := by
  simp [piOrbitRelQuotientDiffeomorph, Basis.ofZLatticeBasis_restrictScalars]

/-- The identification of the standard torus with {lean}`ι → AddCircle p` has derivative {lean}`p`
times the identity of $`\iota \to \mathbb{R}` at every point. -/
@[simp]
theorem mfderiv_piOrbitRelQuotientDiffeomorph_mk (hn : n ≠ 0) (x v : ι → ℝ) (i : ι) :
    mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (piOrbitRelQuotientDiffeomorph p ι n)
        (Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) x) v i =
      p * v i := by
  rw [piOrbitRelQuotientDiffeomorph,
    Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk _ _ _ hn,
    Basis.ofZLatticeBasis_restrictScalars, Pi.basisFun_repr]

end AddCircle
