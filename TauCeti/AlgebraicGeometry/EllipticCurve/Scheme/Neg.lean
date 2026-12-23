/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The negation morphism of the projective Weierstrass model

Let $`W` be a Weierstrass curve over a commutative ring $`R`. The change of variables
$`\operatorname{negVariableChange}(W) = \langle-1, 0, -a_1, -a_3\rangle` fixes $`W`, so the
isomorphism $`\operatorname{projModelVariableChangeIso}(W, \operatorname{negVariableChange}(W))` it
induces is, through $`\operatorname{negVariableChange}(W) \cdot W = W`, an automorphism of the
projective Weierstrass model $`\operatorname{projModel}(W)`: the negation morphism
{forward}`WeierstrassCurve.projModelNeg` of $`W`, $`[X : Y : Z] \mapsto [X : -Y - a_1X - a_3Z : Z]`.
It is an involution over $`\operatorname{Spec} R` fixing the zero section, which on points with
homogeneous coordinates $`P` is Mathlib's negation {name}`WeierstrassCurve.Projective.neg`,
$`[P_0 : P_1 : P_2] \mapsto [P_0 : -P_1 - a_1P_0 - a_3P_2 : P_2]`, and it commutes with base change
and with the isomorphisms induced by changes of variables. No ellipticity is needed.

Since every pointed isomorphism of projective models over the same base is induced by a change of
variables ({name}`WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom`),
negation commutes with every morphism of projective models that carries the zero section to the zero
section and is a base change square. This makes the negation of an elliptic curve over a scheme
independent of the local Weierstrass equations used to define it.

## Main definitions

* {forward}`WeierstrassCurve.projModelNeg` of $`W`: the negation morphism
  $`\operatorname{projModel}(W) \longrightarrow \operatorname{projModel}(W)`.

## Main results

* {forward}`WeierstrassCurve.projModelNeg_projModelOver`: negation lies over
  $`\operatorname{Spec} R`.
* {forward}`WeierstrassCurve.projModelZero_projModelNeg`: negation fixes the zero section.
* {forward}`WeierstrassCurve.projModelNeg_projModelNeg`: negation is an involution.
* {forward}`WeierstrassCurve.isIso_projModelNeg`: negation is an isomorphism, its own inverse
  ({forward}`WeierstrassCurve.inv_projModelNeg`).
* {forward}`WeierstrassCurve.projModelPoint_projModelNeg`: negation sends the point with homogeneous
  coordinates $`P` to the point with homogeneous coordinates {name}`WeierstrassCurve.Projective.neg`
  of $`P`.
* {forward}`WeierstrassCurve.projModelAffinePoint_projModelNeg`: negation sends the point
  $`[x : y : 1]` to $`[x : -y - a_1x - a_3 : 1]`.
* {forward}`WeierstrassCurve.projModelAffinePoint_apply_eq_or_eq_projModelNeg_iff`: over a point
  $`s` of $`\operatorname{Spec} R`, the point $`[x_2 : y_2 : 1]` is $`\pm[x_1 : y_1 : 1]` exactly
  when $`x_2 \equiv x_1` modulo $`s`.
* {forward}`WeierstrassCurve.projModelNeg_projModelBaseChange`: negation commutes with the base
  change morphism
  $`\operatorname{projModel}(\operatorname{map}(W, f)) \longrightarrow \operatorname{projModel}(W)`.
* {forward}`WeierstrassCurve.projModelNeg_projModelVariableChangeIso_hom`: negation commutes with
  the isomorphism $`\operatorname{projModel}(C \cdot W) \cong \operatorname{projModel}(W)` induced
  by a change of variables $`C`.
* {forward}`WeierstrassCurve.projModelNeg_comp_hom_of_iso`: negation commutes with every pointed
  isomorphism of projective models over $`\operatorname{Spec} R`.
* {forward}`WeierstrassCurve.projModelNeg_comp_of_isPullback`: negation commutes with every pointed
  cartesian morphism of projective models.
* {forward}`WeierstrassCurve.eq_id_of_projModelAffinePoint_comp_eq`: an automorphism of the
  projective model over $`\operatorname{Spec} R` fixing the zero section and two affine points
  $`(x_1, y_1)`, $`(x_2, y_2)`, with $`x_1 - x_2` and $`2y_1 + a_1x_1 + a_3` units, is the identity.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_, III.2]

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawConstruction.lean][GroupLawConstruction]
(declarations negVec, negGradedQuot, negModelHom, negModelHom_π, negModelHom_negModelHom,
negModelHom_zero and negModelHom_specPoints). Here the morphism is the isomorphism
{name}`WeierstrassCurve.projModelVariableChangeIso` induced by the change of variables
{name}`WeierstrassCurve.negVariableChange`, in place of $`\operatorname{Proj}` of the source's
substitution negVec; the zero section is fixed because every such isomorphism preserves it, in place
of the source's rescaling automorphism allNegGradedQuot; and the points are those of
{name}`WeierstrassCurve.projModelPoint`, for an arbitrary ring homomorphism $`g` from $`R` to $`S`
and a solution with a unit coordinate, in place of the source's field points matched with the points
of $`W` in {name}`WeierstrassCurve.toAffine` form ({name}`WeierstrassCurve.Affine.Point`).

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[GroupLawConstruction]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawConstruction.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The *negation morphism* $`[X : Y : Z] \mapsto [X : -Y - a_1X - a_3Z : Z]` of the projective
Weierstrass model, $`(x, y) \mapsto (x, -y - a_1x - a_3)` on the affine part: the isomorphism
{lean}`projModel (negVariableChange W • W) ≅ projModel W` induced by the change of variables
{lean}`negVariableChange W`, read on {lean}`projModel W` through
{lean}`negVariableChange W • W = W`. It acts on homogeneous coordinates by {name}`Projective.neg`
({forward}`projModelPoint_projModelNeg`). -/
noncomputable def projModelNeg : W.projModel ⟶ W.projModel :=
  eqToHom (congrArg projModel W.negVariableChange_smul_self.symm) ≫
    (W.projModelVariableChangeIso W.negVariableChange).hom

-- `projModelNeg W` is induced by any change of variables equal to `negVariableChange W`.
private theorem projModelNeg_eq {C : VariableChange R} (hC : W.negVariableChange = C)
    (h : C • W = W) :
    W.projModelNeg =
      eqToHom (congrArg projModel h.symm) ≫ (W.projModelVariableChangeIso C).hom := by
  subst hC
  rfl

/-- The negation morphism lies over the base $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem projModelNeg_projModelOver : W.projModelNeg ≫ W.projModelOver = W.projModelOver := by
  rw [projModelNeg, Category.assoc, projModelVariableChangeIso_hom_projModelOver]
  exact eqToHom_projModelOver W.negVariableChange_smul_self.symm

/-- The negation morphism fixes the zero section: $`[0 : 1 : 0] \mapsto [0 : -1 : 0] = [0 : 1 : 0]`.
-/
@[reassoc (attr := simp)]
theorem projModelZero_projModelNeg : W.projModelZero ≫ W.projModelNeg = W.projModelZero := by
  have h := eqToHom_naturality (fun W' : WeierstrassCurve R ↦ W'.projModelZero)
    W.negVariableChange_smul_self.symm
  rw [eqToHom_refl, Category.id_comp] at h
  rw [projModelNeg, reassoc_of% h, projModelZero_projModelVariableChangeIso_hom]

/-- The negation morphism is an involution. -/
@[reassoc (attr := simp)]
theorem projModelNeg_projModelNeg : W.projModelNeg ≫ W.projModelNeg = 𝟙 _ := by
  -- `negVariableChange W * negVariableChange W = 1` induces the identity
  have h := congrArg Iso.hom (W.projModelVariableChangeIso_mul W.negVariableChange
    W.negVariableChange)
  have hC := eqToHom_iso_hom_naturality (fun C ↦ W.projModelVariableChangeIso C)
    W.negVariableChange_mul_self
  rw [eqToHom_refl, Category.comp_id] at hC
  simp only [hC, projModelVariableChangeIso_one, Iso.trans_hom, eqToIso.hom] at h
  rw [projModelNeg, Category.assoc, eqToHom_iso_hom_naturality_assoc
    (fun W' ↦ W'.projModelVariableChangeIso W.negVariableChange)
    W.negVariableChange_smul_self.symm, (eqToHom_comp_iff _ _ _).mp h.symm]
  simp

/-- The negation morphism is an isomorphism, being an involution. -/
instance isIso_projModelNeg : IsIso W.projModelNeg :=
  ⟨W.projModelNeg, W.projModelNeg_projModelNeg, W.projModelNeg_projModelNeg⟩

/-- The negation morphism is its own inverse. -/
@[simp]
theorem inv_projModelNeg : inv W.projModelNeg = W.projModelNeg :=
  IsIso.inv_eq_of_hom_inv_id W.projModelNeg_projModelNeg

/-- The negation morphism sends the point {lean}`projModelPoint W g hP hi` with homogeneous
coordinates {lean}`P` to the point with homogeneous coordinates
$`\operatorname{neg}(P) = [P_0 : -P_1 - a_1P_0 - a_3P_2 : P_2]`, the negation for the curve
{lean}`W.map g`, defined through any chart $`D_+(X_j)` on which the $`j`-th coordinate of
{name}`Projective.neg` $`P` is a unit. Negation fixes $`P_0` and $`P_2` ({name}`Projective.neg_X`,
{name}`Projective.neg_Z`), so for $`j \ne 1` the hypothesis {lean}`hj` says that $`P_j` is a unit.
-/
@[reassoc]
theorem projModelPoint_projModelNeg {S : Type u} [CommRing S] {g : R →+* S} {P : Fin 3 → S}
    {hP : (W.toProjective.map g).Equation P} {i : Fin 3} (hi : IsUnit (P i)) {j : Fin 3}
    (hj : IsUnit ((W.toProjective.map g).neg P j)) :
    W.projModelPoint g hP hi ≫ W.projModelNeg =
      W.projModelPoint g (((W.toProjective.map g).equation_neg P).mpr hP) hj := by
  -- `negVariableChange W`, mapped along `g`, acts on homogeneous coordinates by `Projective.neg`
  have hQ : (W.negVariableChange.map g).toMatrix.mulVec P = (W.toProjective.map g).neg P := by
    rw [← negVariableChange_map]
    exact (W.map g).toMatrix_negVariableChange_mulVec P
  rw [projModelNeg, projModelPoint_eqToHom_assoc W.negVariableChange_smul_self.symm hi,
    projModelPoint_projModelVariableChangeIso_hom hi (hQ ▸ hj)]
  simp only [hQ]

/-- The negation morphism sends the point $`[x : y : 1]` with values in {lean}`R` to the point
$`[x : -y - a_1x - a_3 : 1]`, the negative of $`(x, y)` on the affine curve. -/
@[reassoc (attr := simp)]
theorem projModelAffinePoint_projModelNeg {x y : R} (h : W.toAffine.Equation x y) :
    W.projModelAffinePoint h ≫ W.projModelNeg =
      W.projModelAffinePoint ((W.toAffine.equation_neg x y).mpr h) := by
  rw [projModelNeg, projModelAffinePoint_eqToHom_assoc _ W.negVariableChange_smul_self.symm,
    projModelAffinePoint_projModelVariableChangeIso_hom, projModelAffinePoint_inj]
  refine ⟨by simp, ?_⟩
  simp only [negVariableChange_u, negVariableChange_s, negVariableChange_t, Affine.negY]
  push_cast
  ring

/-- Over a point {lean}`s` of $`\operatorname{Spec} R`, the point $`[x_2 : y_2 : 1]` is
$`[x_1 : y_1 : 1]` or its negative exactly when $`x_2 \equiv x_1` modulo {lean}`s`. -/
theorem projModelAffinePoint_apply_eq_or_eq_projModelNeg_iff {x₁ y₁ x₂ y₂ : R}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (s : Spec (.of R)) :
    W.projModelAffinePoint h₂ s = W.projModelAffinePoint h₁ s ∨
        W.projModelAffinePoint h₂ s = (W.projModelAffinePoint h₁ ≫ W.projModelNeg) s ↔
      x₂ - x₁ ∈ s.asIdeal := by
  rw [projModelAffinePoint_projModelNeg, projModelAffinePoint_apply_eq_iff,
    projModelAffinePoint_apply_eq_iff, ← and_or_left, and_iff_left_iff_imp,
    ← s.isPrime.mul_mem_iff_mem_or_mem]
  -- on the curve, `(y₂ - y₁) (y₂ + y₁ + a₁x₁ + a₃)` is a multiple of `x₂ - x₁`
  have hy : (y₂ - y₁) * (y₂ - W.toAffine.negY x₁ y₁) = (x₂ - x₁) *
      (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄ - W.a₁ * y₂) := by
    rw [Affine.equation_iff] at h₁ h₂
    rw [Affine.negY]
    linear_combination h₂ - h₁
  exact fun hx ↦ hy ▸ Ideal.mul_mem_right _ _ hx

/-- The negation morphism commutes with base change: negation on {lean}`projModel (W.map f)`
followed by the base change morphism {lean}`projModel (W.map f) ⟶ projModel W` along
{lean}`f : R →+* R'` is the base change morphism followed by negation on {lean}`projModel W`. -/
@[reassoc (attr := simp)]
theorem projModelNeg_projModelBaseChange {R' : Type u} [CommRing R'] (f : R →+* R') :
    (W.map f).projModelNeg ≫ W.projModelBaseChange f =
      W.projModelBaseChange f ≫ W.projModelNeg := by
  rw [projModelNeg_eq (W.map f) (W.negVariableChange_map f)
      (by rw [map_variableChange, negVariableChange_smul_self]),
    Category.assoc, projModelVariableChangeIso_hom_projModelBaseChange, eqToHom_trans_assoc,
    projModelNeg, eqToHom_naturality_assoc (fun W' ↦ W'.projModelBaseChange f)
      W.negVariableChange_smul_self.symm]

/-- The negation morphism commutes with the isomorphism {lean}`projModel (C • W) ≅ projModel W`
induced by a change of variables {lean}`C`: negation on {lean}`projModel (C • W)` followed by the
isomorphism is the isomorphism followed by negation on {lean}`projModel W`. -/
@[reassoc (attr := simp)]
theorem projModelNeg_projModelVariableChangeIso_hom (C : VariableChange R) :
    (C • W).projModelNeg ≫ (W.projModelVariableChangeIso C).hom =
      (W.projModelVariableChangeIso C).hom ≫ W.projModelNeg := by
  -- both are induced by `(C • W).negVariableChange * C = C * W.negVariableChange`
  have hmul : (C • W).negVariableChange * C = C * W.negVariableChange := by
    rw [negVariableChange_smul, inv_mul_cancel_right]
  have h₁ := congrArg Iso.hom (W.projModelVariableChangeIso_mul (C • W).negVariableChange C)
  have h₂ := congrArg Iso.hom (W.projModelVariableChangeIso_mul C W.negVariableChange)
  have hC := eqToHom_iso_hom_naturality (fun C ↦ W.projModelVariableChangeIso C) hmul
  rw [eqToHom_refl, Category.comp_id] at hC
  simp only [hC, h₂, Iso.trans_hom, eqToIso.hom] at h₁
  rw [projModelNeg, Category.assoc, (eqToHom_comp_iff _ _ _).mp h₁.symm, projModelNeg,
    eqToHom_iso_hom_naturality_assoc (fun W' ↦ W'.projModelVariableChangeIso C)
      W.negVariableChange_smul_self.symm]
  simp

/-- *Negation commutes with pointed isomorphisms.* An isomorphism
{lean}`e : projModel W ≅ projModel W'` of projective Weierstrass models over
$`\operatorname{Spec} R`, carrying the zero section to the zero section, carries the negation
morphism of {lean}`W` to that of {lean}`W'`. -/
theorem projModelNeg_comp_hom_of_iso {W W' : WeierstrassCurve R} (e : W.projModel ≅ W'.projModel)
    (he : e.hom ≫ W'.projModelOver = W.projModelOver)
    (h0 : W.projModelZero ≫ e.hom = W'.projModelZero) :
    W.projModelNeg ≫ e.hom = e.hom ≫ W'.projModelNeg := by
  -- `e` is induced by a change of variables `C` with `C • W' = W`
  obtain ⟨C, rfl, hC⟩ :=
    (existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e he h0).exists
  rw [eqToHom_refl, Category.id_comp] at hC
  rw [hC]
  exact W'.projModelNeg_projModelVariableChangeIso_hom C

/-- *Negation commutes with pointed cartesian morphisms.* Let {lean}`F : projModel W ⟶ projModel W'`
be a morphism of projective Weierstrass models over {lean}`R` and {lean}`R'`, lying over
$`\psi : \operatorname{Spec} R \longrightarrow \operatorname{Spec} R'`, such that the square formed
by {lean}`F`, the structure morphisms and {lean}`ψ` is a pullback square, and carrying the zero
section to the zero section. Then {lean}`F` carries the negation morphism of {lean}`W` to that of
{lean}`W'`. -/
theorem projModelNeg_comp_of_isPullback {R R' : Type u} [CommRing R] [CommRing R']
    {W : WeierstrassCurve R} {W' : WeierstrassCurve R'} {F : W.projModel ⟶ W'.projModel}
    {ψ : Spec (.of R) ⟶ Spec (.of R')} (hF : IsPullback F W.projModelOver W'.projModelOver ψ)
    (h0 : W.projModelZero ≫ F = ψ ≫ W'.projModelZero) :
    W.projModelNeg ≫ F = F ≫ W'.projModelNeg := by
  -- `ψ` is `Spec φ`, and `F` is the composite of an isomorphism `e` over `Spec R` with the base
  -- change morphism along `φ`
  obtain ⟨φ, rfl⟩ : ∃ φ : R' →+* R, Spec.map (CommRingCat.ofHom φ) = ψ :=
    ⟨(Spec.preimage ψ).hom, by simp⟩
  have hB := W'.isPullback_projModelBaseChange φ
  let e := hF.isoIsPullback _ _ hB
  have he : e.hom ≫ (W'.map φ).projModelOver = W.projModelOver := hF.isoIsPullback_hom_snd _ _ hB
  have hF' : e.hom ≫ W'.projModelBaseChange φ = F := hF.isoIsPullback_hom_fst _ _ hB
  have h0' : W.projModelZero ≫ e.hom = (W'.map φ).projModelZero :=
    hB.hom_ext (by simp [hF', h0, projModelZero_projModelBaseChange]) (by simp [he])
  rw [← hF', reassoc_of% projModelNeg_comp_hom_of_iso e he h0', projModelNeg_projModelBaseChange,
    Category.assoc]

variable {W} in
/-- *An automorphism of the projective model fixing two suitable points is the identity.* Let
{lean}`e : projModel W ⟶ projModel W` be an automorphism over $`\operatorname{Spec} R`, given as a
cartesian square over the identity, which fixes the zero section and the points $`[x_1 : y_1 : 1]`
and $`[x_2 : y_2 : 1]`. If $`x_1 - x_2` and $`y_1 - (-y_1 - a_1x_1 - a_3)` are units, then {lean}`e`
is the identity. Over a field, the conditions say that the two points are distinct from each other
and from the negative of the first point, and that the first point is not its own negative. -/
theorem eq_id_of_projModelAffinePoint_comp_eq {e : W.projModel ⟶ W.projModel}
    (he : IsPullback e W.projModelOver W.projModelOver (𝟙 _))
    (h0 : W.projModelZero ≫ e = W.projModelZero) {x₁ y₁ x₂ y₂ : R}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hx : IsUnit (x₁ - x₂)) (hy : IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (he₁ : W.projModelAffinePoint h₁ ≫ e = W.projModelAffinePoint h₁)
    (he₂ : W.projModelAffinePoint h₂ ≫ e = W.projModelAffinePoint h₂) : e = 𝟙 _ := by
  have := he.isIso_fst_of_isIso
  obtain ⟨C, hC, hCe⟩ := (existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom (asIso e)
    (by simpa using he.w) h0).exists
  rw [asIso_hom] at hCe
  -- a point fixed by `e` is fixed by the change of variables `C`
  have key {x y : R} (h : W.toAffine.Equation x y)
      (hfix : W.projModelAffinePoint h ≫ e = W.projModelAffinePoint h) :
      (C.u : R) ^ 2 * x + C.r = x ∧ (C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t = y := by
    rwa [hCe, projModelAffinePoint_eqToHom_assoc _ hC.symm,
      projModelAffinePoint_projModelVariableChangeIso_hom, projModelAffinePoint_inj] at hfix
  -- `e` commutes with negation, so it also fixes the negative of the first point
  have he₁' := key ((W.toAffine.equation_neg x₁ y₁).mpr h₁) (by
    rw [← W.projModelAffinePoint_projModelNeg h₁, Category.assoc,
      projModelNeg_comp_of_isPullback he (by simpa using h0), reassoc_of% he₁])
  obtain ⟨hx₁, hy₁⟩ := key h₁ he₁
  obtain ⟨hx₂, hy₂⟩ := key h₂ he₂
  rw [hCe]
  exact (eqToHom_comp_projModelVariableChangeIso_hom_eq_id_iff hC).mpr
    (C.eq_one_of_isUnit_sub hx hy hx₁ hx₂ hy₁ he₁'.2 hy₂)

end WeierstrassCurve
