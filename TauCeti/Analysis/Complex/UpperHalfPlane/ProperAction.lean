/-
Copyright (c) 2026 The Tau Ceti authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti authors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper action of $`\operatorname{PSL}(2, \mathbb{R})` on the upper half-plane

The Möbius action of $`\operatorname{PSL}(2, \mathbb{R})` on the upper half-plane is continuous,
transitive, isometric for the hyperbolic metric, and proper. Each of these is descended from the
corresponding property of Mathlib's $`\operatorname{SL}(2, \mathbb{R})` action using the surjective
quotient map $`\operatorname{SL}(2, \mathbb{R}) \to \operatorname{PSL}(2, \mathbb{R})`.

The isometric action extends to the whole of Mathlib's action {name}`UpperHalfPlane.glAction` of
$`\operatorname{GL}(2, \mathbb{R})` and to the induced action of
$`\operatorname{PGL}(2, \mathbb{R})`. This includes the orientation-reversing, antiholomorphic
elements of negative determinant: each is the reflection $`z \mapsto -\operatorname{conj}(z)`, the
action of Mathlib's {name}`UpperHalfPlane.J`, composed with an element of positive determinant.

## Main declarations

* {forward}`TauCeti.UpperHalfPlane.isometry_J_smul`: the action of {name}`UpperHalfPlane.J` is an
  isometry.
* {lean}`IsIsometricSMul (GL (Fin 2) ℝ) UpperHalfPlane` and
  {lean}`IsIsometricSMul (Matrix.ProjGenLinGroup (Fin 2) ℝ) UpperHalfPlane`: every element of
  $`\operatorname{GL}(2, \mathbb{R})` and of $`\operatorname{PGL}(2, \mathbb{R})` acts on
  $`\mathbb{H}` by an isometry of the hyperbolic distance.
* {lean}`∀ (R : Type) [CommRing R] [Algebra R ℝ],
    IsIsometricSMul (Matrix.SpecialLinearGroup (Fin 2) R) UpperHalfPlane` and
  {lean}`∀ (R : Type) [CommRing R] [Algebra R ℝ],
    IsIsometricSMul (Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) UpperHalfPlane`: for a
  commutative ring $`R` with an algebra map to $`\mathbb{R}`, such as $`\mathbb{Z}`, Mathlib's
  action of $`\operatorname{SL}(2, R)` through $`\operatorname{GL}(2, \mathbb{R})` and its
  descent to $`\operatorname{PSL}(2, R)` are isometric.

## References

* Svetlana Katok, _Fuchsian Groups_, Chapter 1.
-/

public section

noncomputable section

open scoped MatrixGroups

open Matrix.SpecialLinearGroup UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The effective $`\operatorname{PSL}(2, \mathbb{R})` action on the upper half-plane is jointly
continuous. -/
instance : ContinuousSMul PSL(2, ℝ) ℍ where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    have hfun :
        (fun p : PSL(2, ℝ) × ℍ ↦ p.1 • p.2) ∘
            Prod.map (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) id =
          fun p : SL(2, ℝ) × ℍ ↦ p.1 • p.2 := by
      funext p
      exact UpperHalfPlane.pslMk_smul p.1 p.2
    rw [hfun]
    exact continuous_smul

/-- The effective $`\operatorname{PSL}(2, \mathbb{R})` action on the upper half-plane is by
hyperbolic isometries. -/
instance : IsIsometricSMul PSL(2, ℝ) ℍ where
  isometry_smul q := by
    induction q using QuotientGroup.induction_on with | _ g =>
    simpa only [UpperHalfPlane.pslMk_smul] using isometry_smul ℍ g

/-- The orientation-reversing involution {name}`UpperHalfPlane.J`,
$`z \mapsto -\operatorname{conj}(z)`, acts on $`\mathbb{H}` by an isometry. -/
theorem isometry_J_smul : Isometry (J • · : ℍ → ℍ) :=
  Isometry.of_dist_eq fun z w ↦ by
    rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, coe_J_smul, coe_J_smul, dist_neg_neg,
      Complex.dist_conj_conj, J_smul_im, J_smul_im]

/-- Every element of $`\operatorname{GL}(2, \mathbb{R})` acts on $`\mathbb{H}` by a hyperbolic
isometry, including the orientation-reversing elements of negative determinant, which act through
complex conjugation. -/
instance : IsIsometricSMul (GL (Fin 2) ℝ) ℍ where
  isometry_smul g := by
    -- an element of positive determinant acts as its normalized representative in `PSL(2, ℝ)`
    have pos (h : GL (Fin 2) ℝ) (hh : 0 < h.det.val) : Isometry (h • · : ℍ → ℍ) := by
      have hiso := isometry_smul ℍ (Matrix.GLPos.toPSL ⟨h, (Matrix.mem_glpos h).2 hh⟩)
      simpa only [Matrix.GLPos.toPSL_smul, Subgroup.mk_smul] using hiso
    rcases g.det.ne_zero.lt_or_gt with hg | hg
    · -- `g = J * (J * g)`, and `J * g` has positive determinant
      have hJg : 0 < (J * g).det.val := by simpa using hg
      have hfun : (g • · : ℍ → ℍ) = (J • ·) ∘ ((J * g) • ·) := by
        funext z
        rw [Function.comp_apply, smul_smul, ← mul_assoc, ← sq, J_sq, one_mul]
      rw [hfun]
      exact isometry_J_smul.comp (pos (J * g) hJg)
    · exact pos g hg

/-- For a commutative ring {lean}`R` with an algebra map to $`\mathbb{R}`, such as $`\mathbb{Z}`,
every element of $`\operatorname{SL}(2, R)` acts on $`\mathbb{H}` by a hyperbolic isometry, the
action of its image in $`\operatorname{GL}(2, \mathbb{R})`. -/
instance {R : Type*} [CommRing R] [Algebra R ℝ] : IsIsometricSMul SL(2, R) ℍ where
  isometry_smul g := isometry_smul ℍ (Matrix.SpecialLinearGroup.mapGL ℝ g)

/-- For a commutative ring {lean}`R` with an algebra map to $`\mathbb{R}`, such as $`\mathbb{Z}`,
every element of $`\operatorname{PSL}(2, R)` acts on $`\mathbb{H}` by a hyperbolic isometry, the
action of any of its representatives in $`\operatorname{SL}(2, R)`. -/
instance {R : Type*} [CommRing R] [Algebra R ℝ] : IsIsometricSMul PSL(2, R) ℍ where
  isometry_smul q := by
    induction q using QuotientGroup.induction_on with | _ g =>
    simpa only [UpperHalfPlane.pslMk_smul] using isometry_smul ℍ g

/-- Every element of $`\operatorname{PGL}(2, \mathbb{R})` acts on $`\mathbb{H}` by a hyperbolic
isometry. -/
instance : IsIsometricSMul PGL(2, ℝ) ℍ where
  isometry_smul g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    simpa only [pglMk_smul] using isometry_smul ℍ g

/-- The effective $`\operatorname{PSL}(2, \mathbb{R})` action on the upper half-plane is transitive.
-/
instance : MulAction.IsPretransitive PSL(2, ℝ) ℍ where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) x y
    exact ⟨(g : PSL(2, ℝ)), by simpa only [UpperHalfPlane.pslMk_smul] using hg⟩

/-- The orbit map at $`I` for the effective $`\operatorname{PSL}(2, \mathbb{R})` action is proper.
-/
theorem isProperMap_psl_smul_I : IsProperMap fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I := by
  apply isProperMap_of_comp_of_surj QuotientGroup.continuous_mk (by fun_prop)
  · have hfun :
        (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) ∘
            (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) =
          fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I := by
      funext g
      exact UpperHalfPlane.pslMk_smul g UpperHalfPlane.I
    rw [hfun]
    exact isProperMap_smul_I
  · exact QuotientGroup.mk_surjective

/-- The effective $`\operatorname{PSL}(2, \mathbb{R})` action on the upper half-plane is proper. -/
instance : ProperSMul PSL(2, ℝ) ℍ :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_psl_smul_I

end TauCeti.UpperHalfPlane
