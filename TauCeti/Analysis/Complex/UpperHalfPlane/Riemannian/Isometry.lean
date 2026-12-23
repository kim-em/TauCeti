/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemannian isometries of the Poincaré upper half-plane

Mathlib's action {name}`UpperHalfPlane.glAction` of $`\operatorname{GL}(2, \mathbb{R})` on the
complex upper half-plane $`\mathbb{H}` sends $`z` to $`(a z + b) / (c z + d)` when $`\det g > 0` and
to $`(a \operatorname{conj}(z) + b) / (c \operatorname{conj}(z) + d)` when $`\det g < 0`. Every
element of $`\operatorname{GL}(2, \mathbb{R})` acts on $`\mathbb{H}` by a real-analytic
diffeomorphism for the real manifold structure $`\mathcal{I}(\mathbb{R}, \mathbb{C})`
({name}`TauCeti.UpperHalfPlane.instContMDiffConstSMulGLReal`).

In the singleton inclusion chart, the real differential at $`z` is Mathlib's
{forward_lean}`UpperHalfPlane.smulFDeriv g z`, namely complex multiplication by
$`\det g / (c z + d)^2` followed by {forward_lean}`UpperHalfPlane.σ g` (the identity for
$`\det g > 0` and complex conjugation for $`\det g < 0`). Both {name}`id` and $`\operatorname{conj}`
preserve the Euclidean inner product on $`\mathbb{C}`, while multiplication by
$`\det g / (c z + d)^2` scales Euclidean lengths by
$`|\det g| / |c z + d|^2 = \operatorname{Im}(g \cdot z) / \operatorname{Im} z`
({name}`UpperHalfPlane.im_smul_eq_div_normSq`). Consequently every element of
$`\operatorname{GL}(2, \mathbb{R})` preserves the Poincaré metric
$`(\operatorname{Re} v \operatorname{Re} w + \operatorname{Im} v \operatorname{Im} w) / (\operatorname{Im} z)^2`
and defines an element of the Riemannian isometry group $`\operatorname{Isom}(\mathbb{H})`.

The resulting group homomorphism {forward}`TauCeti.UpperHalfPlane.glToIsom` descends to
$`\operatorname{PGL}(2, \mathbb{R})`
({forward (full := TauCeti.UpperHalfPlane.pglToIsom)}`pglToIsom`, injective by faithfulness of the
projective action) and restricts to $`\operatorname{SL}(2, R)` and $`\operatorname{PSL}(2, R)`
({forward (full := TauCeti.UpperHalfPlane.slToIsom)}`slToIsom`,
{forward (full := TauCeti.UpperHalfPlane.pslToIsom)}`pslToIsom`) for any coefficient ring $`R` with
an algebra map to $`\mathbb{R}`.

## Main definitions

* {forward}`TauCeti.UpperHalfPlane.glToIsom`, {forward}`TauCeti.UpperHalfPlane.pglToIsom`,
  {forward}`TauCeti.UpperHalfPlane.slToIsom`, {forward}`TauCeti.UpperHalfPlane.pslToIsom`: group
  homomorphisms from $`\operatorname{GL}(2, \mathbb{R})`, $`\operatorname{PGL}(2, \mathbb{R})`,
  $`\operatorname{SL}(2, R)`, and $`\operatorname{PSL}(2, R)` into
  $`\operatorname{Isom}(\mathbb{H})`.

## Main results

* {forward}`UpperHalfPlane.inner_mfderiv_smul`: the differential of $`z \mapsto g \cdot z` preserves
  the Poincaré metric for every $`g \in \operatorname{GL}(2, \mathbb{R})`.
* {forward}`TauCeti.UpperHalfPlane.ker_glToIsom`: the elements of
  $`\operatorname{GL}(2, \mathbb{R})` acting trivially are the scalar matrices.
* {forward}`TauCeti.UpperHalfPlane.pglToIsom_injective` and
  {forward}`TauCeti.UpperHalfPlane.pslToIsom_injective`: the projective homomorphisms into
  $`\operatorname{Isom}(\mathbb{H})` are injective.
* {forward}`TauCeti.UpperHalfPlane.isPretransitive_isom`: $`\operatorname{Isom}(\mathbb{H})` acts
  transitively on $`\mathbb{H}`.

## References

* Svetlana Katok, _Fuchsian Groups_, University of Chicago Press (1992), §§1.1–1.2.
* Alan Beardon, _The Geometry of Discrete Groups_, Springer GTM 91 (1983), §7.2.
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 3.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

noncomputable section

namespace TauCeti.UpperHalfPlane

open _root_.UpperHalfPlane

/-- The differential of $`z \mapsto g \cdot z` preserves the Poincaré metric: every element of
$`\operatorname{GL}(2, \mathbb{R})` acts on the upper half-plane by a Riemannian isometry. -/
theorem _root_.UpperHalfPlane.inner_mfderiv_smul (g : GL (Fin 2) ℝ) (z : ℍ)
    (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • ·) z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • ·) z w) =
      inner ℝ v w := by
  rw [(g • z).inner_tangentSpace, z.inner_tangentSpace,
    Matrix.GeneralLinearGroup.tangentSpaceCastModel_mfderiv_smul g z v,
    Matrix.GeneralLinearGroup.tangentSpaceCastModel_mfderiv_smul g z w,
    Matrix.GeneralLinearGroup.inner_smulFDeriv_apply]
  have hz := z.im_pos.ne'
  field_simp

/-- The group homomorphism sending each element of $`\operatorname{GL}(2, \mathbb{R})` to the
Riemannian isometry it induces on the Poincaré upper half-plane $`\mathbb{H}`. Positive-determinant
matrices act holomorphically and negative-determinant matrices act antiholomorphically. -/
def glToIsom : GL (Fin 2) ℝ →* Isom 𝓘(ℝ, ℂ) ℍ where
  toFun g :=
    { toDiffeomorph := Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ g
      inner_mfderiv' z v w := by
        rw [Diffeomorph.coe_constSmul]
        exact inner_mfderiv_smul g z v w }
  map_one' := by
    ext z
    simp [← RiemannianIsometry.coe_toDiffeomorph]
  map_mul' g h := by
    ext z
    simp [← RiemannianIsometry.coe_toDiffeomorph, mul_smul]

/-- The underlying diffeomorphism of {lean}`glToIsom g`
  is {lean}`Diffeomorph.constSmul (M := ℍ) 𝓘(ℝ, ℂ) ∞ g`. -/
@[simp]
theorem toDiffeomorph_glToIsom (g : GL (Fin 2) ℝ) :
    (glToIsom g).toDiffeomorph = Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ g := (rfl)

/-- {lean}`glToIsom g` acts on $`\mathbb{H}` by $`g \cdot z`. -/
@[simp]
theorem glToIsom_apply (g : GL (Fin 2) ℝ) (z : ℍ) : glToIsom g z = g • z := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, toDiffeomorph_glToIsom]
  exact Diffeomorph.constSmul_apply (I := 𝓘(ℝ, ℂ)) (n := ∞) g z

/-- The inverse of {lean}`glToIsom g` acts on $`\mathbb{H}` by $`g^{-1} \cdot z`. -/
@[simp]
theorem glToIsom_symm_apply (g : GL (Fin 2) ℝ) (z : ℍ) : (glToIsom g).symm z = g⁻¹ • z := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, glToIsom_apply]

/-- The group homomorphism sending each element of $`\operatorname{PGL}(2, \mathbb{R})` to the
Riemannian isometry it induces on the Poincaré upper half-plane $`\mathbb{H}`. -/
def pglToIsom : PGL(2, ℝ) →* Isom 𝓘(ℝ, ℂ) ℍ :=
  Matrix.ProjGenLinGroup.lift glToIsom <| by
    ext u z
    simp

/-- {name}`pglToIsom` extends {name}`glToIsom` along the quotient projection
{lean}`GL (Fin 2) ℝ →* PGL(2, ℝ)`. -/
@[simp]
theorem pglToIsom_mk (g : GL (Fin 2) ℝ) :
    pglToIsom (Matrix.ProjGenLinGroup.mk g) = glToIsom g := (rfl)

/-- Composing {name}`pglToIsom` with {name}`Matrix.ProjGenLinGroup.mk` recovers {name}`glToIsom`. -/
@[simp]
theorem pglToIsom_comp_mk : pglToIsom.comp Matrix.ProjGenLinGroup.mk = glToIsom := (rfl)

/-- {lean}`pglToIsom q` acts on $`\mathbb{H}` by $`q \cdot z`. -/
@[simp]
theorem pglToIsom_apply (q : PGL(2, ℝ)) (z : ℍ) : pglToIsom q z = q • z := by
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simp

/-- The inverse of {lean}`pglToIsom q` acts on $`\mathbb{H}` by $`q^{-1} \cdot z`. -/
@[simp]
theorem pglToIsom_symm_apply (q : PGL(2, ℝ)) (z : ℍ) : (pglToIsom q).symm z = q⁻¹ • z := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, pglToIsom_apply]

/-- The underlying diffeomorphism of {lean}`pglToIsom q`
  is {lean}`Diffeomorph.constSmul (M := ℍ) 𝓘(ℝ, ℂ) ∞ q`. -/
@[simp]
theorem toDiffeomorph_pglToIsom (q : PGL(2, ℝ)) :
    (pglToIsom q).toDiffeomorph = Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ q := by
  ext z
  simp

/-- $`\operatorname{PGL}(2, \mathbb{R})` embeds faithfully into the Riemannian isometry group of
$`\mathbb{H}`. -/
theorem pglToIsom_injective : Function.Injective pglToIsom :=
  fun _ _ h ↦ eq_of_smul_eq_smul fun z : ℍ ↦ by
    simpa only [pglToIsom_apply] using DFunLike.congr_fun h z

/-- The group homomorphism sending each element of $`\operatorname{SL}(2, R)` to its Riemannian
isometry of $`\mathbb{H}`. -/
def slToIsom {R : Type*} [CommRing R] [Algebra R ℝ] : SL(2, R) →* Isom 𝓘(ℝ, ℂ) ℍ :=
  glToIsom.comp (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- {lean}`slToIsom g` acts on $`\mathbb{H}` by $`g \cdot z`. -/
@[simp]
theorem slToIsom_apply {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) (z : ℍ) :
    slToIsom g z = g • z := by
  simp [slToIsom, MulAction.compHom_smul_def]

/-- The inverse of {lean}`slToIsom g` acts on $`\mathbb{H}` by $`g^{-1} \cdot z`. -/
@[simp]
theorem slToIsom_symm_apply {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) (z : ℍ) :
    (slToIsom g).symm z = g⁻¹ • z := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, slToIsom_apply]

/-- The underlying diffeomorphism of {lean}`slToIsom g`
  is {lean}`Diffeomorph.constSmul (M := ℍ) 𝓘(ℝ, ℂ) ∞ g`. -/
@[simp]
theorem toDiffeomorph_slToIsom {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    (slToIsom g).toDiffeomorph = Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ g := by
  ext z
  simp

/-- Restricting {name}`glToIsom` along $`\operatorname{mapGL}(\mathbb{R})` gives {name}`slToIsom`.
-/
@[simp]
theorem glToIsom_mapGL {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    glToIsom (Matrix.SpecialLinearGroup.mapGL ℝ g) = slToIsom g := (rfl)

/-- The group homomorphism sending each element of $`\operatorname{PSL}(2, R)` to its holomorphic
Riemannian isometry of the Poincaré upper half-plane. -/
def pslToIsom {R : Type*} [CommRing R] [Algebra R ℝ] : PSL(2, R) →* Isom 𝓘(ℝ, ℂ) ℍ :=
  QuotientGroup.lift (Subgroup.center SL(2, R)) slToIsom fun c hc ↦ by
    ext z
    simpa [slToIsom_apply] using smul_eq_self_of_mem_center c hc z

/-- {name}`pslToIsom` sends the class of $`g : \operatorname{SL}(2, R)` to {lean}`slToIsom g`. -/
@[simp]
theorem pslToIsom_mk {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    pslToIsom (g : PSL(2, R)) = slToIsom g := (rfl)

/-- {lean}`pslToIsom q` acts on $`\mathbb{H}` by $`q \cdot z`. -/
@[simp]
theorem pslToIsom_apply {R : Type*} [CommRing R] [Algebra R ℝ] (q : PSL(2, R)) (z : ℍ) :
    pslToIsom q z = q • z := by
  refine QuotientGroup.induction_on q fun g ↦ ?_
  simp

/-- The inverse of {lean}`pslToIsom q` acts on $`\mathbb{H}` by $`q^{-1} \cdot z`. -/
@[simp]
theorem pslToIsom_symm_apply {R : Type*} [CommRing R] [Algebra R ℝ] (q : PSL(2, R)) (z : ℍ) :
    (pslToIsom q).symm z = q⁻¹ • z := by
  rw [← RiemannianIsometry.inv_apply, ← map_inv, pslToIsom_apply]

/-- The underlying diffeomorphism of {lean}`pslToIsom q`
  is {lean}`Diffeomorph.constSmul (M := ℍ) 𝓘(ℝ, ℂ) ∞ q`. -/
@[simp]
theorem toDiffeomorph_pslToIsom {R : Type*} [CommRing R] [Algebra R ℝ] (q : PSL(2, R)) :
    (pslToIsom q).toDiffeomorph = Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ q := by
  ext z
  simp

/-- Restricting {name}`pglToIsom` along the canonical inclusion
{lean}`(Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) →* PGL(2, ℝ))` gives
{name}`pslToIsom`. -/
@[simp]
theorem pglToIsom_toPGL (q : PSL(2, ℝ)) :
    pglToIsom (Matrix.ProjectiveSpecialLinearGroup.toPGL q) = pslToIsom q := by
  ext z
  simp

/-- Whenever $`\operatorname{PSL}(2, R)` acts faithfully on $`\mathbb{H}` (for instance
$`R = \mathbb{R}` or $`R = \mathbb{Z}`), {name}`pslToIsom` is injective. -/
theorem pslToIsom_injective {R : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul PSL(2, R) ℍ] :
    Function.Injective (pslToIsom (R := R)) :=
  fun _ _ h ↦ eq_of_smul_eq_smul fun z : ℍ ↦ by
    simpa only [pslToIsom_apply] using DFunLike.congr_fun h z

/-- As a function, the Riemannian isometry attached to $`g \in \operatorname{GL}(2, \mathbb{R})` is
$`(g \cdot \cdot)`. -/
theorem coe_glToIsom (g : GL (Fin 2) ℝ) : ⇑(glToIsom g) = (g • ·) :=
  funext (glToIsom_apply g)

/-- As a function, the inverse of the Riemannian isometry attached to
$`g \in \operatorname{GL}(2, \mathbb{R})` is $`(g^{-1} \cdot \cdot)`. -/
theorem coe_glToIsom_symm (g : GL (Fin 2) ℝ) : ⇑(glToIsom g).symm = (g⁻¹ • ·) :=
  funext (glToIsom_symm_apply g)

/-- Nonzero scalar matrices act on $`\mathbb{H}` by the identity isometry. -/
@[simp]
theorem glToIsom_scalar (u : ℝˣ) : glToIsom (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 :=
  RiemannianIsometry.ext fun z ↦ by
    rw [glToIsom_apply, glScalar_smul, RiemannianIsometry.one_apply]

/-- As a function, the Riemannian isometry attached to $`q \in \operatorname{PGL}(2, \mathbb{R})` is
$`(q \cdot \cdot)`. -/
theorem coe_pglToIsom (q : PGL(2, ℝ)) : ⇑(pglToIsom q) = (q • ·) :=
  funext (pglToIsom_apply q)

/-- As a function, the inverse of the Riemannian isometry attached to
$`q \in \operatorname{PGL}(2, \mathbb{R})` is $`(q^{-1} \cdot \cdot)`. -/
theorem coe_pglToIsom_symm (q : PGL(2, ℝ)) : ⇑(pglToIsom q).symm = (q⁻¹ • ·) :=
  funext (pglToIsom_symm_apply q)

/-- The elements of $`\operatorname{GL}(2, \mathbb{R})` acting on $`\mathbb{H}` by the identity
isometry are the scalar matrices, which form the centre. -/
@[simp]
theorem ker_glToIsom : glToIsom.ker = Subgroup.center (GL (Fin 2) ℝ) := by
  rw [← pglToIsom_comp_mk, MonoidHom.ker_comp_of_injective _ _ pglToIsom_injective,
    Matrix.ProjGenLinGroup.ker_mk]


/-- The Riemannian isometry group of the Poincaré upper half-plane acts transitively on
$`\mathbb{H}`, so $`\mathbb{H}` is a homogeneous Riemannian manifold. -/
instance isPretransitive_isom : MulAction.IsPretransitive (Isom 𝓘(ℝ, ℂ) ℍ) ℍ :=
  .of_smul_eq glToIsom fun {g z} ↦ glToIsom_apply g z

end TauCeti.UpperHalfPlane

end
