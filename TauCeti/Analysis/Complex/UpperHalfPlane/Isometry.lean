/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Topology.MetricSpace.IsometricSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The isometry group of the upper half-plane is $`\operatorname{PGL}(2, \mathbb{R})`

Mathlib's action {name}`UpperHalfPlane.glAction` of $`\operatorname{GL}(2, \mathbb{R})` on
$`\mathbb{H}` sends $`z` to $`(az + b)/(cz + d)` when $`\det g > 0` and to
$`(a \operatorname{conj}(z) + b)/(c \operatorname{conj}(z) + d)` when $`\det g < 0`. Mathlib proves
that $`\operatorname{SL}(2, \mathbb{R})` acts by isometries of the hyperbolic distance, and the
{name}`IsIsometricSMul` instances of {module}`TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction`
extend that to the whole of $`\operatorname{GL}(2, \mathbb{R})`, including the
orientation-reversing, antiholomorphic elements of negative determinant, and to
$`\operatorname{PGL}(2, \mathbb{R})`. Among these, {name}`UpperHalfPlane.J`
$`= \operatorname{diag}(-1, 1)` acts by the reflection $`z \mapsto -\operatorname{conj}(z)` in the
imaginary axis ({name}`TauCeti.UpperHalfPlane.isometry_J_smul`).

Conversely, every map $`f : \mathbb{H} \to \mathbb{H}` preserving the hyperbolic distance, with no
differentiability or surjectivity assumed, is the action of exactly one element of
$`\operatorname{PGL}(2, \mathbb{R})`. Composing with an element of
$`\operatorname{PSL}(2, \mathbb{R})` that moves $`f(i)` and $`f(2i)` back to $`i` and $`2i`, one
obtains an isometry fixing both points. By {name}`UpperHalfPlane.cosh_dist`, the distances from a
point $`x + iy` to $`i` and to $`2i` determine $`y` and $`x^2`, so this isometry is $`z \mapsto z`
or $`z \mapsto -\operatorname{conj}(z)` at each point. After composing with $`J` if necessary, it
also fixes $`1 + i`, and the distance to $`1 + i` then determines the sign of $`x`. Uniqueness is
the faithfulness of the action. Hence the action identifies $`\operatorname{PGL}(2, \mathbb{R})`
with the group $`\mathbb{H} \simeq_{\mathrm{i}} \mathbb{H}` of distance-preserving bijections of
$`\mathbb{H}`.

## Main declarations

* {forward}`Isometry.exists_pgl_smul_eq` and {forward}`Isometry.existsUnique_pgl_smul_eq`: every
  isometry $`\mathbb{H} \to \mathbb{H}` is the action of exactly one element of
  $`\operatorname{PGL}(2, \mathbb{R})`.
* {forward}`TauCeti.UpperHalfPlane.pglEquivIsometryEquiv`: the group isomorphism
  $`\operatorname{PGL}(2, \mathbb{R}) \simeq_{*} (\mathbb{H} \simeq_{\mathrm{i}} \mathbb{H})`.

## References

* Svetlana Katok, _Fuchsian Groups_, §1.1.
* Alan Beardon, _The Geometry of Discrete Groups_, §7.2.
* John Voight, _Quaternion Algebras_, Springer GTM 288 (2021), Lemma 33.4.11 and
  Theorem 33.5.5.
-/

public section

noncomputable section

open UpperHalfPlane
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- For a fixed point {lean}`p`, the hyperbolic distance from {lean}`p` determines
$`((\operatorname{re} - \operatorname{re}(p))^2 + \operatorname{im}^2 + \operatorname{im}(p)^2) / \operatorname{im}`,
by {name}`UpperHalfPlane.cosh_dist'`. -/
private lemma sq_div_im_eq_of_dist_eq {p z w : ℍ} (h : dist w p = dist z p) :
    ((w.re - p.re) ^ 2 + w.im ^ 2 + p.im ^ 2) / w.im =
      ((z.re - p.re) ^ 2 + z.im ^ 2 + p.im ^ 2) / z.im := by
  have hc := congrArg Real.cosh h
  rw [cosh_dist', cosh_dist'] at hc
  field_simp at hc ⊢
  linarith

/-- The point $`2i`. -/
private def twoI : ℍ := ⟨⟨0, 2⟩, two_pos⟩

/-- The point $`1 + i`. -/
private def oneAddI : ℍ := ⟨⟨1, 1⟩, one_pos⟩

@[simp] private lemma twoI_re : twoI.re = 0 := rfl
@[simp] private lemma twoI_im : twoI.im = 2 := rfl
@[simp] private lemma oneAddI_re : oneAddI.re = 1 := rfl
@[simp] private lemma oneAddI_im : oneAddI.im = 1 := rfl

/-- The hyperbolic distances from a point $`x + iy` to $`i` and to $`2i` determine $`y` and $`x^2`.
-/
private lemma im_eq_and_re_sq_eq_of_dist_eq {z w : ℍ} (hI : dist w I = dist z I)
    (h2 : dist w twoI = dist z twoI) : w.im = z.im ∧ w.re ^ 2 = z.re ^ 2 := by
  have h₁ := sq_div_im_eq_of_dist_eq hI
  have h₂ := sq_div_im_eq_of_dist_eq h2
  simp only [I_re, I_im, twoI_re, twoI_im] at h₁ h₂
  have hz := z.im_pos
  field_simp at h₁ h₂
  have him : w.im = z.im := by linear_combination (h₁ - h₂) / 3
  refine ⟨him, ?_⟩
  rw [him] at h₁
  have h : (w.re ^ 2 - z.re ^ 2) * z.im = 0 := by linear_combination h₁
  linear_combination (mul_eq_zero.1 h).resolve_right hz.ne'

/-- A point of $`\mathbb{H}` is determined by its hyperbolic distances to $`i`, $`2i` and $`1 + i`.
-/
private lemma eq_of_dist_eq {z w : ℍ} (hI : dist w I = dist z I)
    (h2 : dist w twoI = dist z twoI) (h11 : dist w oneAddI = dist z oneAddI) : w = z := by
  obtain ⟨him, hre⟩ := im_eq_and_re_sq_eq_of_dist_eq hI h2
  have h₃ := sq_div_im_eq_of_dist_eq h11
  simp only [oneAddI_re, oneAddI_im, him] at h₃
  field_simp at h₃
  have hre' : w.re = z.re := by nlinarith
  exact ext_re_im hre' him

private lemma dist_I_twoI : dist I twoI = Real.log 2 := by
  rw [dist_of_re_eq (by simp [I_re]), I_im, twoI_im, Real.log_one, Real.dist_eq, zero_sub,
    abs_neg, abs_of_pos (Real.log_pos one_lt_two)]

private lemma geodesicLine_one_log_two : geodesicLine 1 (Real.log 2) = twoI :=
  coe_injective (coe_geodesicLine_one_log two_pos)

open Matrix.ProjectiveSpecialLinearGroup in
/-- Every map of the upper half-plane preserving the hyperbolic distance is the action of an element
of $`\operatorname{PGL}(2, \mathbb{R})`. Neither surjectivity nor differentiability is assumed. -/
theorem _root_.Isometry.exists_pgl_smul_eq {f : ℍ → ℍ} (hf : Isometry f) :
    ∃ c : PGL(2, ℝ), ∀ z, c • z = f z := by
  -- move `f i` and `f (2i)` back to `i` and `2i` by an element `h` of `PSL(2, ℝ)`
  obtain ⟨g, hg₀, hg⟩ := exists_geodesicLine_zero_eq_and_dist_eq (f I) (f twoI)
  set h := toPGL g
  have hFI : h⁻¹ • f I = I := by
    rw [← map_inv, toPGL_smul, ← hg₀, smul_geodesicLine, inv_mul_cancel, geodesicLine_zero,
      one_smul]
  have hF2 : h⁻¹ • f twoI = twoI := by
    rw [← map_inv, toPGL_smul, ← hg, smul_geodesicLine, inv_mul_cancel, hf.dist_eq, dist_I_twoI,
      geodesicLine_one_log_two]
  have hF : Isometry fun z ↦ h⁻¹ • f z := (isometry_smul ℍ h⁻¹).comp hf
  -- the result sends `1 + i` to `±1 + i`; if needed, `J` corrects the sign and keeps `i`, `2i`
  obtain ⟨c₀, hc₀I, hc₀2, hc₀⟩ : ∃ c₀ : PGL(2, ℝ),
      c₀ • I = I ∧ c₀ • twoI = twoI ∧ c₀ • h⁻¹ • f oneAddI = oneAddI := by
    obtain ⟨him, hre⟩ := im_eq_and_re_sq_eq_of_dist_eq (z := oneAddI) (w := h⁻¹ • f oneAddI)
      (by simpa only [hFI] using hF.dist_eq oneAddI I)
      (by simpa only [hF2] using hF.dist_eq oneAddI twoI)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hre with hre | hre
    · exact ⟨1, one_smul _ _, one_smul _ _, by rw [one_smul]; exact ext_re_im hre him⟩
    · refine ⟨Matrix.ProjGenLinGroup.mk J, ?_, ?_, ?_⟩ <;> rw [pglMk_smul] <;>
        apply ext_re_im <;> simp [hre, him, I_re, I_im]
  -- the isometry `z ↦ c₀ • h⁻¹ • f z` fixes `i`, `2i` and `1 + i`, so it is the identity
  refine ⟨h * c₀⁻¹, fun z ↦ ?_⟩
  have hG : Isometry fun z ↦ c₀ • h⁻¹ • f z := (isometry_smul ℍ c₀).comp hF
  have hdist (p : ℍ) (hp : c₀ • h⁻¹ • f p = p) : dist (c₀ • h⁻¹ • f z) p = dist z p := by
    simpa only [hp] using hG.dist_eq z p
  have key : c₀ • h⁻¹ • f z = z :=
    eq_of_dist_eq (hdist I (by rw [hFI, hc₀I])) (hdist twoI (by rw [hF2, hc₀2])) (hdist _ hc₀)
  conv_lhs => rw [← key]
  simp [smul_smul]

/-- Every map of the upper half-plane preserving the hyperbolic distance is the action of exactly
one element of $`\operatorname{PGL}(2, \mathbb{R})`. -/
theorem _root_.Isometry.existsUnique_pgl_smul_eq {f : ℍ → ℍ} (hf : Isometry f) :
    ∃! c : PGL(2, ℝ), ∀ z, c • z = f z := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  exact ⟨c, hc, fun c' hc' ↦ eq_of_smul_eq_smul fun z ↦ (hc' z).trans (hc z).symm⟩

/-- The isometry group {lean}`ℍ ≃ᵢ ℍ` of the upper half-plane, for the hyperbolic distance, is
$`\operatorname{PGL}(2, \mathbb{R})` acting by {name}`UpperHalfPlane.glAction`: Möbius
transformations for positive determinant and their compositions with
$`z \mapsto -\operatorname{conj}(z)` for negative determinant. -/
def pglEquivIsometryEquiv : PGL(2, ℝ) ≃* (ℍ ≃ᵢ ℍ) :=
  MulEquiv.ofBijective (IsometryEquiv.constSMulHom PGL(2, ℝ) ℍ)
    -- stated as `Function.Bijective` so that `MulEquiv.ofBijective_apply` applies by `simp`
    (show Function.Bijective (IsometryEquiv.constSMulHom PGL(2, ℝ) ℍ) from
      ⟨IsometryEquiv.constSMulHom_injective PGL(2, ℝ) ℍ,
        fun f ↦ f.isometry.exists_pgl_smul_eq.imp fun _ hc ↦ IsometryEquiv.ext fun z ↦ by
          simpa using hc z⟩)

/-- {lean}`pglEquivIsometryEquiv c` is the action of {lean}`c` on $`\mathbb{H}`. -/
@[simp]
theorem pglEquivIsometryEquiv_apply (c : PGL(2, ℝ)) (z : ℍ) :
    pglEquivIsometryEquiv c z = c • z := by
  simp [pglEquivIsometryEquiv]

/-- The inverse of the isometry {lean}`pglEquivIsometryEquiv c` is the action of $`c^{-1}` on
$`\mathbb{H}`. -/
@[simp]
theorem pglEquivIsometryEquiv_symm_apply (c : PGL(2, ℝ)) (z : ℍ) :
    (pglEquivIsometryEquiv c).symm z = c⁻¹ • z := by
  rw [IsometryEquiv.symm_apply_eq, pglEquivIsometryEquiv_apply, smul_inv_smul]

/-- The element of $`\operatorname{PGL}(2, \mathbb{R})` attached to an isometry acts on
$`\mathbb{H}` as that isometry. -/
@[simp]
theorem pglEquivIsometryEquiv_symm_smul (f : ℍ ≃ᵢ ℍ) (z : ℍ) :
    pglEquivIsometryEquiv.symm f • z = f z := by
  rw [← pglEquivIsometryEquiv_apply, MulEquiv.apply_symm_apply]

end TauCeti.UpperHalfPlane
