/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
public import Mathlib.Topology.Algebra.Group.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa decomposition of $`\operatorname{SL} n \mathbb{R}`

Every real matrix of determinant one factors uniquely as $`g = k a u`, with $`k` special orthogonal,
$`a` diagonal with positive diagonal entries and determinant one, and $`u` upper unitriangular, and
the three factors depend continuously on $`g`. This is the Iwasawa decomposition $`G = K A N` of the
real Lie group $`G = \operatorname{SL} n \mathbb{R}`, with maximal compact subgroup
$`K = \operatorname{SO}(n)`, $`A` the positive diagonal matrices of determinant one, and $`N` the
upper unitriangular matrices.

The three factors are the preimages under {name}`Matrix.SpecialLinearGroup.toGL` of the three
factors {forward_lean}`unitarySubgroup (GL (Fin n) ℝ)`,
{forward_lean}`TauCeti.posDiagonalSubgroup (Fin n) ℝ` and
{forward_lean}`TauCeti.upperUnitriangularGroup (Fin n) ℝ` of the Iwasawa decomposition
{name}`TauCeti.iwasawaHomeomorph` of $`\operatorname{GL} n \mathbb{R}`; the first preimage is
$`\operatorname{SO}(n)` by {name}`TauCeti.toGL_mem_unitarySubgroup_iff`. The homeomorphism
{forward_lean}`TauCeti.iwasawaSLHomeomorph n` from $`K \times A \times N` to
$`\operatorname{SL} n \mathbb{R}` is given by multiplication, and its inverse is the restriction of
the inverse for $`\operatorname{GL} n \mathbb{R}`
({forward}`TauCeti.iwasawaHomeomorph_symm_toGL`).

## The restriction

Let $`g = k a u` be the decomposition of $`g` in $`\operatorname{GL} n \mathbb{R}`. The factor $`u`
has determinant one, $`a` has positive determinant, and $`k` has determinant $`\pm1`, being
orthogonal. So $`\det g = 1` forces $`\det k = \det a = 1`: the three factors already lie in
$`\operatorname{SL} n \mathbb{R}`, and the decomposition of $`\operatorname{GL} n \mathbb{R}`
restricts to $`\operatorname{SL} n \mathbb{R}`. Continuity of the factors follows from continuity
for $`\operatorname{GL} n \mathbb{R}`, because $`\operatorname{SL} n \mathbb{R}` carries the
topology induced along {name (full := Matrix.SpecialLinearGroup.toGL)}`toGL`
({name}`Matrix.SpecialLinearGroup.isEmbedding_toGL`).

## Main definitions

* {forward_lean}`TauCeti.iwasawaSLHomeomorph n`: the Iwasawa decomposition, the homeomorphism from
  $`\operatorname{SO}(n) \times A \times N` to $`\operatorname{SL} n \mathbb{R}` sending
  $`(k, a, u)` to $`k a u`.

## Main results

* {forward}`TauCeti.iwasawaSLHomeomorph_apply`: the decomposition multiplies the three factors.
* {forward}`TauCeti.iwasawaHomeomorph_symm_toGL`: the factors of a determinant-one matrix in
  $`\operatorname{GL} n \mathbb{R}` are the images of its factors in
  $`\operatorname{SL} n \mathbb{R}`.
* {forward}`Matrix.SpecialLinearGroup.existsUnique_iwasawa`: every real matrix of determinant one is
  uniquely $`k a u`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Birkhäuser, 2002,
  Section VI.4 (the Iwasawa decomposition).
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup

namespace TauCeti

variable {n : ℕ}

/-- If $`k a u` has determinant one, for {lean}`k` orthogonal, {lean}`a` positive diagonal and
{lean}`u` upper unitriangular, then {lean}`k` and {lean}`a` have determinant one. -/
private theorem det_eq_one_of_det_mul_mul_eq_one {k a u : GL (Fin n) ℝ}
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hu : u ∈ upperUnitriangularGroup (Fin n) ℝ)
    (h : GeneralLinearGroup.det (k * a * u) = 1) :
    GeneralLinearGroup.det k = 1 ∧ GeneralLinearGroup.det a = 1 := by
  simp only [Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_mul, det_mul,
    (UpperUnitriangularGroup.mem_iff.1 hu).det_eq_one, mul_one, Units.val_one] at h ⊢
  have ha₀ := det_pos_of_mem_posDiagonalSubgroup ha
  -- `k kᵀ = 1`, so `det k` squares to one; it is positive since `det k * det a = 1`.
  have hk₂ : (k : Matrix (Fin n) (Fin n) ℝ).det * (k : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    simpa [det_transpose] using congrArg det (mem_unitarySubgroup_GL_iff.1 hk)
  have hk₀ : 0 < (k : Matrix (Fin n) (Fin n) ℝ).det := by
    by_contra hneg
    nlinarith
  obtain hk₁ | hk₁ := mul_self_eq_one_iff.1 hk₂
  · exact ⟨hk₁, by rwa [hk₁, one_mul] at h⟩
  · linarith

/-- The Iwasawa factors in $`\operatorname{GL} n \mathbb{R}` of a matrix of determinant one. -/
private def slFactors (g : SpecialLinearGroup (Fin n) ℝ) :
    unitarySubgroup (GL (Fin n) ℝ) × posDiagonalSubgroup (Fin n) ℝ ×
      upperUnitriangularGroup (Fin n) ℝ :=
  (iwasawaHomeomorph ℝ n).symm (toGL g)

private theorem slFactors_mul (g : SpecialLinearGroup (Fin n) ℝ) :
    ((slFactors g).1 : GL (Fin n) ℝ) * (slFactors g).2.1 * (slFactors g).2.2 = toGL g := by
  have h := (iwasawaHomeomorph ℝ n).apply_symm_apply (toGL g)
  rwa [iwasawaHomeomorph_apply, Algebra.algebraMap_self, GeneralLinearGroup.map_id,
    MonoidHom.id_apply] at h

private theorem det_slFactors (g : SpecialLinearGroup (Fin n) ℝ) :
    GeneralLinearGroup.det ((slFactors g).1 : GL (Fin n) ℝ) = 1 ∧
      GeneralLinearGroup.det ((slFactors g).2.1 : GL (Fin n) ℝ) = 1 :=
  det_eq_one_of_det_mul_mul_eq_one (slFactors g).1.property (slFactors g).2.1.property
      (slFactors g).2.2.property
    (by rw [slFactors_mul, coeToGL_det])

private theorem det_slFactors_unitriangular (g : SpecialLinearGroup (Fin n) ℝ) :
    GeneralLinearGroup.det ((slFactors g).2.2 : GL (Fin n) ℝ) = 1 :=
  Units.ext <| by
    rw [GeneralLinearGroup.val_det_apply, Units.val_one,
      (UpperUnitriangularGroup.mem_iff.1 (slFactors g).2.2.property).det_eq_one]

/-- The special orthogonal factor of the Iwasawa decomposition of {lean}`g`. -/
private def slOrthogonal (g : SpecialLinearGroup (Fin n) ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  toGLKerEquiv.symm ⟨(slFactors g).1, (det_slFactors g).1⟩

/-- The positive diagonal factor of the Iwasawa decomposition of {lean}`g`. -/
private def slDiagonal (g : SpecialLinearGroup (Fin n) ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  toGLKerEquiv.symm ⟨(slFactors g).2.1, (det_slFactors g).2⟩

/-- The upper unitriangular factor of the Iwasawa decomposition of {lean}`g`. -/
private def slUnitriangular (g : SpecialLinearGroup (Fin n) ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  toGLKerEquiv.symm ⟨(slFactors g).2.2, det_slFactors_unitriangular g⟩

private theorem toGL_slOrthogonal (g : SpecialLinearGroup (Fin n) ℝ) :
    toGL (slOrthogonal g) = (slFactors g).1 :=
  congrArg Subtype.val (toGLKerEquiv.apply_symm_apply _)

private theorem toGL_slDiagonal (g : SpecialLinearGroup (Fin n) ℝ) :
    toGL (slDiagonal g) = (slFactors g).2.1 :=
  congrArg Subtype.val (toGLKerEquiv.apply_symm_apply _)

private theorem toGL_slUnitriangular (g : SpecialLinearGroup (Fin n) ℝ) :
    toGL (slUnitriangular g) = (slFactors g).2.2 :=
  congrArg Subtype.val (toGLKerEquiv.apply_symm_apply _)

/-- The Iwasawa factors in $`\operatorname{GL} n \mathbb{R}` of $`k a u` are {lean}`k`, {lean}`a`
and {lean}`u`, for {lean}`k`, {lean}`a`, {lean}`u` in the three factors of
$`\operatorname{SL} n \mathbb{R}`. -/
private theorem slFactors_mul_mul {k a u : SpecialLinearGroup (Fin n) ℝ}
    (hk : toGL k ∈ unitarySubgroup (GL (Fin n) ℝ)) (ha : toGL a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hu : toGL u ∈ upperUnitriangularGroup (Fin n) ℝ) :
    slFactors (k * a * u) = (⟨toGL k, hk⟩, ⟨toGL a, ha⟩, ⟨toGL u, hu⟩) :=
  (iwasawaHomeomorph ℝ n).symm_apply_eq.2 <| by
    simp only [iwasawaHomeomorph_apply, Algebra.algebraMap_self, GeneralLinearGroup.map_id,
      MonoidHom.id_apply, map_mul]

variable (n) in
/-- *The Iwasawa decomposition of $`\operatorname{SL} n \mathbb{R}`.* Multiplication
$`(k, a, u) \mapsto k a u` is a homeomorphism from the product of the special orthogonal group, the
positive diagonal matrices of determinant one and the upper unitriangular matrices onto
$`\operatorname{SL} n \mathbb{R}`. The three factors are the preimages under {name}`toGL` of the
three factors of the Iwasawa decomposition of $`\operatorname{GL} n \mathbb{R}`. -/
def iwasawaSLHomeomorph :
    (unitarySubgroup (GL (Fin n) ℝ)).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
        (posDiagonalSubgroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
        (upperUnitriangularGroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ≃ₜ
      SpecialLinearGroup (Fin n) ℝ where
  toFun x := x.1 * x.2.1 * x.2.2
  invFun g :=
    (⟨slOrthogonal g, Subgroup.mem_comap.2 <| (toGL_slOrthogonal g).symm ▸
        (slFactors g).1.property⟩,
      ⟨slDiagonal g, Subgroup.mem_comap.2 <| (toGL_slDiagonal g).symm ▸ (slFactors g).2.1.property⟩,
      ⟨slUnitriangular g,
        Subgroup.mem_comap.2 <| (toGL_slUnitriangular g).symm ▸ (slFactors g).2.2.property⟩)
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩⟩
    have h := slFactors_mul_mul (Subgroup.mem_comap.1 hk) (Subgroup.mem_comap.1 ha)
      (Subgroup.mem_comap.1 hu)
    -- each factor of `k * a * u` maps under `toGL` to the corresponding factor in `GL n ℝ`
    have hK : slOrthogonal (k * a * u) = k := toGL_injective <| by
      rw [toGL_slOrthogonal, h]
    have hA : slDiagonal (k * a * u) = a := toGL_injective <| by
      rw [toGL_slDiagonal, h]
    have hU : slUnitriangular (k * a * u) = u := toGL_injective <| by
      rw [toGL_slUnitriangular, h]
    exact Prod.ext (Subtype.ext hK) (Prod.ext (Subtype.ext hA) (Subtype.ext hU))
  right_inv g := toGL_injective <| by
    rw [map_mul, map_mul, toGL_slOrthogonal, toGL_slDiagonal, toGL_slUnitriangular, slFactors_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hF : Continuous (slFactors (n := n)) :=
      (iwasawaHomeomorph ℝ n).symm.continuous.comp continuous_toGL
    have hK : Continuous (slOrthogonal (n := n)) := isEmbedding_toGL.continuous_iff.2 <| by
      simpa only [Function.comp_def, toGL_slOrthogonal] using
        continuous_subtypeVal.comp (continuous_fst.comp hF)
    have hA : Continuous (slDiagonal (n := n)) := isEmbedding_toGL.continuous_iff.2 <| by
      simpa only [Function.comp_def, toGL_slDiagonal] using
        continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp hF))
    have hU : Continuous (slUnitriangular (n := n)) := isEmbedding_toGL.continuous_iff.2 <| by
      simpa only [Function.comp_def, toGL_slUnitriangular] using
        continuous_subtypeVal.comp (continuous_snd.comp (continuous_snd.comp hF))
    exact (hK.subtype_mk _).prodMk ((hA.subtype_mk _).prodMk (hU.subtype_mk _))

/-- The Iwasawa decomposition of $`\operatorname{SL} n \mathbb{R}` multiplies its three factors. -/
@[simp]
theorem iwasawaSLHomeomorph_apply
    (x : (unitarySubgroup (GL (Fin n) ℝ)).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
      (posDiagonalSubgroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
      (upperUnitriangularGroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _)) :
    iwasawaSLHomeomorph n x = x.1 * x.2.1 * x.2.2 :=
  (rfl)

/-- *The Iwasawa decomposition of $`\operatorname{GL} n \mathbb{R}` restricts to
$`\operatorname{SL} n \mathbb{R}`*: the factors in $`\operatorname{GL} n \mathbb{R}` of a matrix of
determinant one are the images under {name}`toGL` of its factors in
$`\operatorname{SL} n \mathbb{R}`. -/
theorem iwasawaHomeomorph_symm_toGL (g : SpecialLinearGroup (Fin n) ℝ) :
    (iwasawaHomeomorph ℝ n).symm (toGL g) =
      (⟨toGL ((iwasawaSLHomeomorph n).symm g).1, ((iwasawaSLHomeomorph n).symm g).1.property⟩,
        ⟨toGL ((iwasawaSLHomeomorph n).symm g).2.1, ((iwasawaSLHomeomorph n).symm g).2.1.property⟩,
        ⟨toGL ((iwasawaSLHomeomorph n).symm g).2.2, ((iwasawaSLHomeomorph n).symm g).2.2.property⟩)
            :=
  (iwasawaHomeomorph ℝ n).symm_apply_eq.2 <| by
    conv_lhs => rw [← (iwasawaSLHomeomorph n).apply_symm_apply g]
    rw [iwasawaSLHomeomorph_apply, iwasawaHomeomorph_apply, Algebra.algebraMap_self,
      GeneralLinearGroup.map_id, MonoidHom.id_apply, map_mul, map_mul]

end TauCeti

namespace Matrix.SpecialLinearGroup

open TauCeti

/-- *Every real matrix of determinant one is uniquely $`k a u`*, with $`k` special orthogonal, $`a`
diagonal with positive diagonal entries and $`u` upper unitriangular, all three of determinant
one. -/
theorem existsUnique_iwasawa {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ) :
    ∃! x : (unitarySubgroup (GL (Fin n) ℝ)).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
        (posDiagonalSubgroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _) ×
        (upperUnitriangularGroup (Fin n) ℝ).comap (toGL : SpecialLinearGroup (Fin n) ℝ →* _),
      (x.1 : SpecialLinearGroup (Fin n) ℝ) * x.2.1 * x.2.2 = g :=
  (iwasawaSLHomeomorph n).bijective.existsUnique g

end Matrix.SpecialLinearGroup
