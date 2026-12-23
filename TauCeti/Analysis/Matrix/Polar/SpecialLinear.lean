/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Analysis.Matrix.Polar.Deformation
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.DeformationRetraction
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{SL}(n, \mathbb{k})` and $`\operatorname{PSL}(n, \mathbb{k})` deformation retract
onto $`\operatorname{SU}(n)` and $`\operatorname{PSU}(n)`

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, the polar deformation
$`A \mapsto P^{1 - t} \cdot U` of an invertible matrix $`A = P \cdot U`
({name}`Matrix.GeneralLinearGroup.polarDeformation`) preserves determinant one, and the unitary
factor of a matrix of determinant one again has determinant one. So the polar deformation restricts
to a strong deformation retraction of $`\operatorname{SL}(n, \mathbb{k})` onto
$`\operatorname{SU}(n)` ($`\operatorname{SO}(n)` when $`\mathbb{k} = \mathbb{R}`)
({forward}`Matrix.SpecialLinearGroup.polarHomotopy`), ending at the polar unitary factor
({forward}`Matrix.SpecialLinearGroup.polarRetraction`), and the inclusion
$`\operatorname{SU}(n) \to \operatorname{SL}(n, \mathbb{k})` is a homotopy equivalence
({forward}`Matrix.SpecialLinearGroup.polarHomotopyEquiv`).

The polar deformation commutes with left multiplication by unitary matrices, and every central
element of $`\operatorname{SL}(n, \mathbb{k})` is a unitary scalar matrix. So the deformation
descends to the projective special linear group
$`\operatorname{PSL}(n, \mathbb{k}) = \operatorname{SL}(n, \mathbb{k}) / Z`, with its quotient
topology: it is a strong deformation retraction of $`\operatorname{PSL}(n, \mathbb{k})` onto the
projective special unitary group $`\operatorname{PSU}(n)`, the image of $`\operatorname{SU}(n)`
({forward}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopy`), and the inclusion
$`\operatorname{PSU}(n) \to \operatorname{PSL}(n, \mathbb{k})` is a homotopy equivalence
({forward}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopyEquiv`). The descent is the general one
of deformation retractions of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)`
commuting with the center ({name}`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`).

For $`n = 2` and $`\mathbb{k} = \mathbb{C}` this deforms the Möbius group of the Riemann sphere onto
its rotation group $`\operatorname{PSU}(2)`.

## Main definitions

* {forward}`Matrix.SpecialLinearGroup.polarRetraction`: the retraction
  $`\operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)` onto the polar unitary factor.
* {forward}`Matrix.SpecialLinearGroup.polarHomotopy`: the strong deformation retraction of
  $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)`, as a homotopy relative to
  $`\operatorname{SU}(n)` from the identity to the retraction.
* {forward}`Matrix.SpecialLinearGroup.polarHomotopyEquiv`: the homotopy equivalence
  $`\operatorname{SU}(n) \simeq_h \operatorname{SL}(n, \mathbb{k})`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.polarRetraction`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopy`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopyEquiv`: the same for
  $`\operatorname{PSL}(n, \mathbb{k})` and $`\operatorname{PSU}(n)`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.polarRetraction_toSL_mul`,
  {forward}`Matrix.SpecialLinearGroup.polarHomotopy_toSL_mul`: the retraction and the deformation of
  $`\operatorname{SL}(n, \mathbb{k})` commute with left multiplication by $`\operatorname{SU}(n)`.
* {forward}`Matrix.SpecialLinearGroup.coe_polarRetraction_neg`: the retraction is odd when $`n` has
  even cardinality.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopy_mk`: the deformation of
  $`\operatorname{PSL}(n, \mathbb{k})` is induced by that of $`\operatorname{SL}(n, \mathbb{k})`.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5.
* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 1.
-/

public section

noncomputable section

open scoped unitInterval ContinuousMap MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix.SpecialLinearGroup

open Matrix.specialUnitaryGroup GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The determinant of a matrix of $`\operatorname{SL}(n, R)` has norm one. -/
theorem norm_det_eq_one {R : Type*} [CommRing R] [Norm R] [NormOneClass R]
    (g : SpecialLinearGroup n R) : ‖(g : Matrix n n R).det‖ = 1 := by
  rw [g.property, norm_one]

variable (n 𝕜) in
/-- *The polar retraction* $`\operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)`, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: the unitary factor $`U` of the polar decomposition
$`g = P \cdot U`, which has determinant one. -/
def polarRetraction : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜) where
  toFun g := ⟨(toGL g).polarUnitary, mem_specialUnitaryGroup_iff.mpr
    ⟨((toGL g).polarUnitary).property, det_polarUnitary_of_det_eq_one _
        (coe_GL_coe_matrix g ▸ g.property)⟩⟩
  continuous_toFun :=
    ((contMDiff_coe_polarUnitary (n := n) (𝕜 := 𝕜) (k := 0)).continuous.comp
      continuous_toGL).subtype_mk _

/-- The polar retraction of {lean}`g` is the polar unitary factor of {lean}`g`. -/
@[simp]
theorem coe_polarRetraction_apply (g : SpecialLinearGroup n 𝕜) :
    (polarRetraction n 𝕜 g : Matrix n n 𝕜) = (toGL g).polarUnitary :=
  (rfl)

/-- The polar retraction $`U` of {lean}`g` and the positive factor $`\sqrt{g^H g}` form the right
polar decomposition $`g = U \sqrt{g^H g}`. -/
theorem coe_polarRetraction_mul_sqrt_star_mul_self (g : SpecialLinearGroup n 𝕜) :
    (polarRetraction n 𝕜 g : Matrix n n 𝕜) * CFC.sqrt (star (g : Matrix n n 𝕜) * g) = g := by
  simpa only [coe_polarRetraction_apply, coe_GL_coe_matrix] using
    Units.polarUnitary_mul_sqrt_star_mul (toGL g)

/-- The polar retraction fixes the special unitary matrices. -/
@[simp]
theorem polarRetraction_toSL (k : specialUnitaryGroup n 𝕜) :
    polarRetraction n 𝕜 (toSL k) = k := by
  ext : 1
  rw [coe_polarRetraction_apply, toGL_toSL, Units.polarUnitary_toUnits, Submonoid.coe_inclusion]

/-- The polar retraction commutes with left multiplication by $`\operatorname{SU}(n)`. -/
@[simp]
theorem polarRetraction_toSL_mul (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜) :
    polarRetraction n 𝕜 (toSL k * g) = k * polarRetraction n 𝕜 g := by
  ext : 1
  have h := Units.polarUnitary_unitary_mul_mul_unitary (toGL g)
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup k) 1
  rw [map_one, mul_one, mul_one, ← toGL_toSL, ← map_mul] at h
  rw [coe_polarRetraction_apply, h, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_inclusion,
    coe_polarRetraction_apply]

/-- The polar retraction is odd: when {lean}`n` has even cardinality, so that
$`-g \in \operatorname{SL}(n, \mathbb{k})`, the unitary factor of $`-g = \sqrt{g g^H} (-U)` is minus
the unitary factor $`U` of {lean}`g`. -/
theorem coe_polarRetraction_neg [Fact (Even (Fintype.card n))] (g : SpecialLinearGroup n 𝕜) :
    (polarRetraction n 𝕜 (-g) : Matrix n n 𝕜) = -(polarRetraction n 𝕜 g : Matrix n n 𝕜) := by
  rw [coe_polarRetraction_apply, coe_polarRetraction_apply, toGL_neg, Units.polarUnitary_neg,
    Unitary.coe_neg]

/-- The matrix $`g^H g` of $`g \in \operatorname{SL}(n, \mathbb{k})` has determinant one. -/
theorem det_star_mul_self (g : SpecialLinearGroup n 𝕜) :
    (star (g : Matrix n n 𝕜) * g).det = 1 := by
  rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_coe, star_one, one_mul]

/-- The positive factor $`\sqrt{g^H g}` of $`g \in \operatorname{SL}(n, \mathbb{k})` has determinant
one.
-/
theorem det_sqrt_star_mul_self (g : SpecialLinearGroup n 𝕜) :
    (CFC.sqrt (star (g : Matrix n n 𝕜) * g)).det = 1 := by
  rw [det_sqrt_star_mul, det_coe, norm_one, RCLike.ofReal_one]

/-- Left multiplication by a special unitary matrix {lean}`k` fixes $`g^H g`:
$`(k g)^H (k g) = g^H g`. -/
theorem star_mul_self_toSL_mul (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜) :
    star ((toSL k * g : SpecialLinearGroup n 𝕜) : Matrix n n 𝕜) *
        (toSL k * g : SpecialLinearGroup n 𝕜) =
      star (g : Matrix n n 𝕜) * g := by
  rw [coe_mul, coe_toSL, star_mul, mul_assoc, ← mul_assoc (star (k : Matrix n n 𝕜)),
    Unitary.star_mul_self_of_mem (specialUnitaryGroup_le_unitaryGroup k.property), one_mul]

variable (n 𝕜) in
/-- *$`\operatorname{SL}(n, \mathbb{k})` deformation retracts onto $`\operatorname{SU}(n)`*, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. The polar deformation
$`P \cdot U \mapsto P^{1 - t} \cdot U` runs from the identity to the polar retraction followed by
the inclusion $`\operatorname{SU}(n) \to \operatorname{SL}(n, \mathbb{k})`, and fixes
$`\operatorname{SU}(n)` throughout. -/
def polarHomotopy :
    (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp
        (polarRetraction n 𝕜))
      (Set.range toSL) where
  toFun p := ⟨polarDeformation (toGL p.2) p.1,
    det_polarDeformation_of_det_eq_one (coe_GL_coe_matrix p.2 ▸ p.2.property) _⟩
  continuous_toFun := by
    have h := (GeneralLinearGroup.polarHomotopy n 𝕜).continuous.comp
      (continuous_fst.prodMk (continuous_toGL.comp continuous_snd) :
        Continuous fun p : I × SpecialLinearGroup n 𝕜 ↦ (p.1, toGL p.2))
    simp only [Function.comp_def, polarHomotopy_apply] at h
    exact (Units.continuous_val.comp h).subtype_mk _
  map_zero_left g := Subtype.ext (by simp)
  map_one_left g := Subtype.ext (by simp)
  prop' t := by
    rintro _ ⟨k, rfl⟩
    have h : polarDeformation (toGL (toSL k)) t = toGL (toSL k) := by
      rw [toGL_toSL, polarDeformation_toUnits]
    exact Subtype.ext ((congrArg Units.val h).trans (coe_GL_coe_matrix _))

/-- The polar homotopy of $`\operatorname{SL}(n, \mathbb{k})` is the polar deformation of
$`\operatorname{GL}(n, \mathbb{k})`. -/
@[simp]
theorem toGL_polarHomotopy_apply (t : I) (g : SpecialLinearGroup n 𝕜) :
    toGL (polarHomotopy n 𝕜 (t, g)) = polarDeformation (toGL g) t :=
  Units.ext (rfl)

/-- The polar homotopy commutes with left multiplication by $`\operatorname{SU}(n)`. -/
theorem polarHomotopy_toSL_mul (t : I) (k : specialUnitaryGroup n 𝕜)
    (g : SpecialLinearGroup n 𝕜) :
    polarHomotopy n 𝕜 (t, toSL k * g) = toSL k * polarHomotopy n 𝕜 (t, g) := by
  apply toGL_injective
  have h := polarDeformation_unitary_mul_mul_unitary t (toGL g)
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup k) 1
  rw [map_one, mul_one, mul_one, ← toGL_toSL] at h
  rw [map_mul, toGL_polarHomotopy_apply, toGL_polarHomotopy_apply, map_mul, h]

variable (n 𝕜) in
/-- *$`\operatorname{SU}(n)` is homotopy equivalent to $`\operatorname{SL}(n, \mathbb{k})`*, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, through the inclusion, with homotopy inverse the polar
retraction. -/
def polarHomotopyEquiv : specialUnitaryGroup n 𝕜 ≃ₕ SpecialLinearGroup n 𝕜 where
  toFun := ⟨toSL, continuous_toSL⟩
  invFun := polarRetraction n 𝕜
  left_inv := by
    rw [show (polarRetraction n 𝕜).comp ⟨toSL, continuous_toSL⟩ = ContinuousMap.id _ from
      ContinuousMap.ext polarRetraction_toSL]
  right_inv := ⟨(polarHomotopy n 𝕜).toHomotopy.symm⟩

@[simp]
theorem polarHomotopyEquiv_apply (k : specialUnitaryGroup n 𝕜) :
    polarHomotopyEquiv n 𝕜 k = toSL k :=
  (rfl)

@[simp]
theorem polarHomotopyEquiv_symm_apply (g : SpecialLinearGroup n 𝕜) :
    (polarHomotopyEquiv n 𝕜).symm g = polarRetraction n 𝕜 g :=
  (rfl)

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.specialUnitaryGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

variable (n 𝕜) in
/-- *The polar retraction* $`\operatorname{PSL}(n, \mathbb{k}) \to \operatorname{PSU}(n)`, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, induced by the polar retraction
$`\operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)`: the class of $`g` goes to the class of
its polar unitary factor. -/
def polarRetraction :
    C(ProjectiveSpecialLinearGroup n 𝕜, (toPSL : specialUnitaryGroup n 𝕜 →* _).range) :=
  descendRetraction (SpecialLinearGroup.polarRetraction n 𝕜)
    fun k g _ => SpecialLinearGroup.polarRetraction_toSL_mul k g

variable (n 𝕜) in
/-- The polar retraction of $`\operatorname{PSL}(n, \mathbb{k})` is the descent of the polar
retraction of $`\operatorname{SL}(n, \mathbb{k})`. -/
theorem polarRetraction_eq_descendRetraction :
    polarRetraction n 𝕜 = descendRetraction (SpecialLinearGroup.polarRetraction n 𝕜)
      fun k g _ => SpecialLinearGroup.polarRetraction_toSL_mul k g :=
  (rfl)

/-- The polar retraction sends the class of {lean}`g` to the class of its polar unitary factor. -/
@[simp]
theorem polarRetraction_mk (g : SpecialLinearGroup n 𝕜) :
    polarRetraction n 𝕜 (g : ProjectiveSpecialLinearGroup n 𝕜) =
      toPSL.rangeRestrict (SpecialLinearGroup.polarRetraction n 𝕜 g) :=
  descendRetraction_mk _ _ g

/-- The polar retraction fixes $`\operatorname{PSU}(n)`. -/
theorem polarRetraction_toPSL (k : specialUnitaryGroup n 𝕜) :
    polarRetraction n 𝕜 (toPSL k) = toPSL.rangeRestrict k := by
  rw [polarRetraction_eq_descendRetraction]
  exact descendRetraction_toPSL _ _ SpecialLinearGroup.polarRetraction_toSL k

variable (n 𝕜) in
/-- *$`\operatorname{PSL}(n, \mathbb{k})` deformation retracts onto $`\operatorname{PSU}(n)`*, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: the homotopy induced by the polar homotopy of
$`\operatorname{SL}(n, \mathbb{k})` runs from the identity to the polar retraction followed by the
inclusion $`\operatorname{PSU}(n) \to \operatorname{PSL}(n, \mathbb{k})`, and fixes
$`\operatorname{PSU}(n)` throughout. -/
def polarHomotopy :
    (ContinuousMap.id (ProjectiveSpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup n 𝕜 →* _).range, ProjectiveSpecialLinearGroup n 𝕜)).comp
          (polarRetraction n 𝕜))
      ((toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range) :=
  descendHomotopyRel (SpecialLinearGroup.polarHomotopy n 𝕜)
    fun t k g _ => SpecialLinearGroup.polarHomotopy_toSL_mul t k g

/-- The polar homotopy of $`\operatorname{PSL}(n, \mathbb{k})` is induced by that of
$`\operatorname{SL}(n, \mathbb{k})`. -/
@[simp]
theorem polarHomotopy_mk (t : I) (g : SpecialLinearGroup n 𝕜) :
    polarHomotopy n 𝕜 (t, (g : ProjectiveSpecialLinearGroup n 𝕜)) =
      (SpecialLinearGroup.polarHomotopy n 𝕜 (t, g) : SpecialLinearGroup n 𝕜) :=
  descendHomotopyRel_mk _ _ t g

variable (n 𝕜) in
/-- *$`\operatorname{PSU}(n)` is homotopy equivalent to $`\operatorname{PSL}(n, \mathbb{k})`*, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, through the inclusion, with homotopy inverse the polar
retraction. -/
def polarHomotopyEquiv :
    (toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range ≃ₕ
      ProjectiveSpecialLinearGroup n 𝕜 where
  toFun := ⟨Subtype.val, continuous_subtypeVal⟩
  invFun := polarRetraction n 𝕜
  left_inv := by
    rw [show (polarRetraction n 𝕜).comp ⟨Subtype.val, continuous_subtypeVal⟩ =
        ContinuousMap.id _ from ContinuousMap.ext ?_]
    rintro ⟨_, k, rfl⟩
    exact polarRetraction_toPSL k
  right_inv := ⟨(polarHomotopy n 𝕜).toHomotopy.symm⟩

@[simp]
theorem polarHomotopyEquiv_apply
    (x : (toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range) :
    polarHomotopyEquiv n 𝕜 x = x :=
  (rfl)

@[simp]
theorem polarHomotopyEquiv_symm_apply (x : ProjectiveSpecialLinearGroup n 𝕜) :
    (polarHomotopyEquiv n 𝕜).symm x = polarRetraction n 𝕜 x :=
  (rfl)

end Matrix.ProjectiveSpecialLinearGroup
