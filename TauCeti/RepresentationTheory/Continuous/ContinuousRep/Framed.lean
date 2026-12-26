/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
public import TauCeti.RepresentationTheory.OfGL
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Topology.Algebra.Group.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Framed continuous representations

A continuous monoid homomorphism ({name}`ContinuousMonoidHom`)
$`\rho : \Gamma \to \operatorname{GL}_n(A)`, for the units topology on $`\operatorname{GL}_n(A)`,
the group {name}`Matrix.GeneralLinearGroup` of $`n` and $`A`, is a _framed_ representation. It
defines the continuous representation $`\operatorname{ofFramed}(\rho)` on $`n \to A`, by matrix
multiplication. Conversely a continuous representation $`\rho` of a group with continuous inversion
on a module with a finite basis $`b` and its module topology has a frame
$`\operatorname{frame}(b, \rho)`, a continuous monoid homomorphism from $`\Gamma` to
$`\operatorname{GL}_n(A)`, the matrices of the $`\rho g` in $`b`,
with $`\operatorname{ofFramed}(\operatorname{frame}(b, \rho)) \cong \rho`, the converse
$`\operatorname{frame}(\operatorname{basisFun}(A, n), \operatorname{ofFramed}(\rho)) = \rho` for the
standard basis {name}`Pi.basisFun`, and the change-of-basis formula
$`\operatorname{frame}(b', \rho) = P \cdot \operatorname{frame}(b, \rho) \cdot Q`, with $`P` the
matrix {name}`Module.Basis.toMatrix` of $`b'` and $`b`, and $`Q` that of $`b` and $`b'`.

Two framed representations are isomorphic exactly when they are conjugate under
$`\operatorname{GL}_n(A)` ({forward}`TauCeti.ContinuousRep.nonempty_iso_ofFramed_iff`), and the
determinant character of $`\operatorname{ofFramed}(\rho)` is $`\det \circ \rho`
({forward}`TauCeti.ContinuousRep.det_ofFramed`). A continuous ring homomorphism $`f : A \to B`
changes the coefficients of a framed representation entrywise
({forward}`TauCeti.ContinuousRep.framedMap`), functorially in $`f`.

For a group with continuous inversion, a homomorphism from $`\Gamma` to $`\operatorname{GL}_n(A)` is
continuous, hence framed, exactly when its matrix entries are continuous
({name (scope := "TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic")}`MonoidHom.continuous_iff_continuous_matrix_elem`
in {module -checked}`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic`).

## Main definitions

* $`\operatorname{ofFramed}(\rho)`: the continuous representation on $`n \to A` of a framed
  representation $`\rho`, a continuous monoid homomorphism from $`\Gamma` to
  $`\operatorname{GL}_n(A)`,, with underlying linear representation
  {name}`Representation.ofGL` of $`\rho`.
* $`\operatorname{frame}(b, \rho)`: the frame of a continuous representation in a basis $`b`.
* $`\operatorname{ofFramedFrameIso}(b, \rho)`:
  $`\operatorname{ofFramed}(\operatorname{frame}(b, \rho)) \cong \rho`.
* $`\operatorname{framedMap}(f, hf, \rho)`: entrywise coefficient change along a continuous
  ring homomorphism $`f` from $`A` to $`B`.

## Main results

* {forward}`TauCeti.ContinuousRep.frame_pi_basisFun_ofFramed`: the frame of
  $`\operatorname{ofFramed}(\rho)` in the standard basis is $`\rho`.
* {forward}`TauCeti.ContinuousRep.frame_eq_mul_mul`: the change-of-basis formula.
* {forward}`TauCeti.ContinuousRep.nonempty_iso_ofFramed_iff`: isomorphism classes of framed
  representations are $`\operatorname{GL}_n(A)`-conjugacy classes.
* {forward}`TauCeti.ContinuousRep.det_ofFramed`:
  $`\det(\operatorname{ofFramed}(\rho)) = \det \circ \rho`.

## References

* H. Darmon, F. Diamond, R. Taylor, _Fermat's Last Theorem_, revised version (2007) of Current
  Developments in Mathematics 1995, §2.1, p. 52.
* K. A. Ribet, _A modular construction of unramified p-extensions of $`\mathbb{Q}(\mu_p)`_, Invent.
  Math. 34 (1976), §2, p. 154.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.ContinuousRep

variable {Γ A : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] {n : Type*} [Fintype n] [DecidableEq n]

section ofFramed

/-- *The continuous representation of a framed representation* $`\rho`, a continuous monoid
homomorphism from $`\Gamma` to $`\operatorname{GL}_n(A)`,: $`g` acts on $`n \to A` by the matrix
$`\rho g`. Joint continuity is continuity of the matrix entries. -/
def ofFramed (ρ : Γ →ₜ* GL n A) : ContinuousRep Γ A (n → A) where
  toRepresentation := Representation.ofGL (ρ : Γ →* GL n A)
  continuous_action := by
    refine (TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix
      (Pi.basisFun A n) (Pi.basisFun A n) _).2 ?_
    simp only [LinearMap.toMatrix_eq_toMatrix', Representation.ofGL_apply, Matrix.toLin'_apply',
      Matrix.toMatrix'_mulVecLin]
    exact Units.continuous_val.comp ρ.continuous

@[simp]
theorem ofFramed_apply (ρ : Γ →ₜ* GL n A) (g : Γ) (v : n → A) :
    ofFramed ρ g v = (ρ g : Matrix n n A) *ᵥ v :=
  (LinearMap.congr_fun (Representation.ofGL_apply (ρ : Γ →* GL n A) g) v).trans
    (Matrix.mulVecLin_apply _ v)

theorem ofFramed_apply_eq_toLin' (ρ : Γ →ₜ* GL n A) (g : Γ) :
    ofFramed ρ g = Matrix.toLin' (ρ g : Matrix n n A) :=
  Representation.ofGL_apply (ρ : Γ →* GL n A) g

@[simp]
theorem toRepresentation_ofFramed (ρ : Γ →ₜ* GL n A) :
    (ofFramed ρ).toRepresentation = Representation.ofGL (ρ : Γ →* GL n A) :=
  (rfl)

end ofFramed

/-- *Isomorphism classes of framed representations are conjugacy classes*: {lean}`ofFramed ρ` and
{lean}`ofFramed σ` are isomorphic exactly when $`\sigma = P \rho P^{-1}` for some
$`P \in \operatorname{GL}_n(A)`. -/
theorem nonempty_iso_ofFramed_iff (ρ σ : Γ →ₜ* GL n A) :
    Nonempty (Iso (ofFramed ρ) (ofFramed σ)) ↔ ∃ P : GL n A, ∀ g, σ g = P * ρ g * P⁻¹ := by
  constructor
  · rintro ⟨e⟩
    -- `e` is an equivalence of the representations `Representation.ofGL ρ` and `ofGL σ`
    obtain ⟨Q, hQ⟩ := e.toRepresentationEquiv.symm.exists_conj_ofGL
    exact ⟨Q, hQ⟩
  · rintro ⟨P, hP⟩
    let L : (n → A) ≃ₗ[A] (n → A) := Matrix.GeneralLinearGroup.toLin P |>.toLinearEquiv
    refine ⟨Iso.ofEquiv (.mk L fun g => LinearMap.ext fun v => ?_)⟩
    have hg : (σ g : Matrix n n A) * P = P * ρ g := by simp [hP g, mul_assoc]
    have := congr_arg (fun M => M *ᵥ v) hg
    simpa [L, ofFramed_apply, Matrix.mulVec_mulVec] using this.symm

section Group

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- *The determinant of a framed representation* is the determinant of its matrices. -/
@[simp]
theorem det_ofFramed (ρ : Γ →ₜ* GL n A) :
    (ofFramed ρ).det = Matrix.GeneralLinearGroup.det.comp (ρ : Γ →* GL n A) := by
  ext g
  simp [ofFramed_apply_eq_toLin', Matrix.det_mulVecLin]

end Group


section Frame

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ] {M : Type*}
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]

/-- *The frame of a continuous representation* in a finite basis {lean}`b`: the matrices of the
$`\rho g` in {lean}`b`, a continuous homomorphism into $`\operatorname{GL}_n(A)`. -/
def frame (b : Module.Basis n A M) (ρ : ContinuousRep Γ A M) : Γ →ₜ* GL n A where
  toMonoidHom := (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
    ρ.toRepresentation.asGroupHom
  continuous_toFun := (MonoidHom.continuous_iff_continuous_val _).2 (ρ.continuous_toMatrix b)

@[simp]
theorem coe_frame_apply (b : Module.Basis n A M) (ρ : ContinuousRep Γ A M) (g : Γ) :
    (frame b ρ g : Matrix n n A) = LinearMap.toMatrix b b (ρ g) :=
  (rfl)

/-- *A framed representation is the frame of its representation* in the standard basis. -/
@[simp]
theorem frame_pi_basisFun_ofFramed (ρ : Γ →ₜ* GL n A) : frame (Pi.basisFun A n) (ofFramed ρ) = ρ :=
  ContinuousMonoidHom.ext fun g => Units.ext <| by
    rw [coe_frame_apply, LinearMap.toMatrix_eq_toMatrix', ofFramed_apply_eq_toLin',
      Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

/-- *Change of basis for frames*:
$`\operatorname{frame}(b', \rho) = P \cdot \operatorname{frame}(b, \rho) \cdot Q`, with $`P` the
matrix {name}`Module.Basis.toMatrix` of $`b'` and $`b`, and $`Q` that of $`b` and $`b'`, where
{lean}`b'.toMatrix b` and {lean}`b.toMatrix b'` are inverse matrices. -/
theorem frame_eq_mul_mul {n' : Type*} [Fintype n'] [DecidableEq n'] (b : Module.Basis n A M)
    (b' : Module.Basis n' A M) (ρ : ContinuousRep Γ A M) (g : Γ) :
    (frame b' ρ g : Matrix n' n' A) =
      b'.toMatrix b * (frame b ρ g : Matrix n n A) * b.toMatrix b' := by
  simp

/-- *A continuous representation is the framed representation of its frame*: the coordinate
isomorphism $`n \to A \simeq M` of the basis {lean}`b` is an isomorphism
$`\operatorname{ofFramed}(\operatorname{frame}(b, \rho)) \cong \rho`.
-/
def ofFramedFrameIso (b : Module.Basis n A M) (ρ : ContinuousRep Γ A M) :
    Iso (ofFramed (frame b ρ)) ρ :=
  Iso.ofEquiv (.mk b.equivFun.symm fun g => LinearMap.ext fun v => b.equivFun.injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      coe_toRepresentation, ofFramed_apply, coe_frame_apply]
    -- The matrix of `ρ g` in `b` acts on the coordinates `v` of `b.equivFun.symm v`.
    rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply])

@[simp]
theorem ofFramedFrameIso_apply (b : Module.Basis n A M) (ρ : ContinuousRep Γ A M) (v : n → A) :
    ofFramedFrameIso b ρ v = b.equivFun.symm v :=
  Iso.ofEquiv_apply _ _

/-- The inverse of {lean}`ofFramedFrameIso b ρ` takes $`x : M` to its coordinates in {lean}`b`. -/
@[simp]
theorem ofFramedFrameIso_symm_apply (b : Module.Basis n A M) (ρ : ContinuousRep Γ A M) (x : M) :
    (ofFramedFrameIso b ρ).symm x = b.equivFun x := by
  rw [← b.equivFun.apply_symm_apply ((ofFramedFrameIso b ρ).symm x), ← ofFramedFrameIso_apply b ρ,
    Iso.apply_symm_apply]

end Frame

section Map

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- *Entrywise coefficient change* of a framed representation along a continuous ring
homomorphism $`f : A \to B`. -/
def framedMap (f : A →+* B) (hf : Continuous f) (ρ : Γ →ₜ* GL n A) : Γ →ₜ* GL n B where
  toMonoidHom := (Matrix.GeneralLinearGroup.map f).comp (ρ : Γ →* GL n A)
  continuous_toFun := hf.generalLinearGroup_map.comp ρ.continuous

omit [IsTopologicalRing A] [IsTopologicalRing B] in
@[simp]
theorem coe_framedMap_apply (f : A →+* B) (hf : Continuous f) (ρ : Γ →ₜ* GL n A) (g : Γ) :
    (framedMap f hf ρ g : Matrix n n B) = (ρ g : Matrix n n A).map f :=
  (rfl)

omit [IsTopologicalRing A] in
/-- Coefficient change along the identity changes nothing. -/
@[simp]
theorem framedMap_id (ρ : Γ →ₜ* GL n A) : framedMap (RingHom.id A) continuous_id ρ = ρ :=
  ContinuousMonoidHom.ext fun g => DFunLike.congr_fun Matrix.GeneralLinearGroup.map_id (ρ g)

omit [IsTopologicalRing A] [IsTopologicalRing B] in
/-- Coefficient change is functorial. -/
@[simp]
theorem framedMap_framedMap {C : Type*} [CommRing C] [TopologicalSpace C]
    (f : A →+* B) (hf : Continuous f) (f' : B →+* C) (hf' : Continuous f') (ρ : Γ →ₜ* GL n A) :
    framedMap f' hf' (framedMap f hf ρ) = framedMap (f'.comp f) (hf'.comp hf) ρ :=
  ContinuousMonoidHom.ext fun g =>
    (DFunLike.congr_fun (Matrix.GeneralLinearGroup.map_comp f f') (ρ g)).symm

end Map

end TauCeti.ContinuousRep
