/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp.Sphere
public import TauCeti.LowDimTopology.Heegaard.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-one Heegaard splitting of the $`3`-sphere

The unit sphere $`S^3 = \{(z, w) \mid \|z\|^2 + \|w\|^2 = 1\}` of $`\mathbb{C}^2` is the union of
the two solid tori $`\|z\| \le \|w\|` and $`\|w\| \le \|z\|`, which meet along the Clifford torus
$`\|z\| = \|w\|`. The first is a copy of $`D^2 \times S^1` through
$`(z, w) \mapsto (z / \|w\|, w / \|w\|)` and the second a copy of $`S^1 \times D^2`. This is the
standard genus-one Heegaard splitting of $`S^3` ({forward}`TauCeti.cliffordHeegaardSplitting`), the
model from which lens spaces are obtained by regluing the two solid tori along a different torus
homeomorphism.

Here $`\mathbb{C}^2` is the $`L^2` product {lean}`WithLp 2 (ℂ × ℂ)`, so that its unit sphere is the
round $`3`-sphere. Transporting along a homeomorphism of unit spheres gives a genus-one Heegaard
splitting of the unit sphere of every four-dimensional real normed space
({forward}`TauCeti.exists_heegaardSplitting_genus_eq_one`). The Heegaard genus of the $`3`-sphere is
still zero ({name}`TauCeti.heegaardGenus_sphere`): a splitting of genus one need not be of minimal
genus.

## Main definitions

* {forward}`TauCeti.cliffordHeegaardSplitting`: the splitting of the unit sphere of $`\mathbb{C}^2`
  into the solid tori $`\|z\| \le \|w\|` and $`\|w\| \le \|z\|`.

## Main results

* {forward}`TauCeti.cliffordHeegaardSplitting_left_inter_right`: the two solid tori meet along the
  Clifford torus $`\|z\| = \|w\|`.
* {forward}`TauCeti.exists_heegaardSplitting_genus_eq_one`: the unit sphere of a four-dimensional
  real normed space has a Heegaard splitting of genus one.

## References

* M. Scharlemann, _Heegaard splittings of compact 3-manifolds_, in *Handbook of Geometric
  Topology*, North-Holland (2002), Section 2.
* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Chapter 9 (the decomposition of $`S^3`
  into two solid tori, and lens spaces).
-/

public section

noncomputable section

open Metric Set

namespace TauCeti

/-- The solid torus $`\|z\| \le \|w\|` in the unit sphere of $`\mathbb{C}^2` is a genus-one
handlebody. -/
private theorem nonempty_homeomorph_setOf_norm_fst_le_norm_snd_handlebody_one :
    Nonempty ({x : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 | ‖(x : WithLp 2 (ℂ × ℂ)).fst‖ ≤
      ‖(x : WithLp 2 (ℂ × ℂ)).snd‖} ≃ₜ handlebody 1) :=
  nonempty_homeomorph_handlebody_one.map fun e ↦
    (sphereProdFstLeHomeomorph ℂ ℂ).trans <|
      SolidTorus.homeomorphBallSphere.symm.trans e.symm

/-- The solid torus $`\|w\| \le \|z\|` in the unit sphere of $`\mathbb{C}^2` is a genus-one
handlebody. -/
private theorem nonempty_homeomorph_setOf_norm_snd_le_norm_fst_handlebody_one :
    Nonempty ({x : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 | ‖(x : WithLp 2 (ℂ × ℂ)).snd‖ ≤
      ‖(x : WithLp 2 (ℂ × ℂ)).fst‖} ≃ₜ handlebody 1) :=
  nonempty_homeomorph_handlebody_one.map fun e ↦
    (sphereProdSndLeHomeomorph ℂ ℂ).trans <| (Homeomorph.prodComm _ _).trans <|
      SolidTorus.homeomorphBallSphere.symm.trans e.symm

/-- The genus-one Heegaard splitting of the unit sphere of $`\mathbb{C}^2` into the solid tori
$`\|z\| \le \|w\|` and $`\|w\| \le \|z\|`, meeting along the Clifford torus $`\|z\| = \|w\|`. -/
def cliffordHeegaardSplitting : HeegaardSplitting (sphere (0 : WithLp 2 (ℂ × ℂ)) 1) where
  genus := 1
  left := {x | ‖(x : WithLp 2 (ℂ × ℂ)).fst‖ ≤ ‖(x : WithLp 2 (ℂ × ℂ)).snd‖}
  right := {x | ‖(x : WithLp 2 (ℂ × ℂ)).snd‖ ≤ ‖(x : WithLp 2 (ℂ × ℂ)).fst‖}
  union_eq_univ := by
    ext x
    simp [le_total]
  inter_eq_frontier_left := by
    rw [frontier_setOf_norm_fst_le_norm_snd]
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm h₁ h₂
    · intro h
      exact ⟨h.le, h.ge⟩
  inter_eq_frontier_right := by
    rw [frontier_setOf_norm_snd_le_norm_fst]
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm h₁ h₂
    · intro h
      exact ⟨h.le, h.ge⟩
  nonempty_homeomorph_left := nonempty_homeomorph_setOf_norm_fst_le_norm_snd_handlebody_one
  nonempty_homeomorph_right := nonempty_homeomorph_setOf_norm_snd_le_norm_fst_handlebody_one

@[simp] theorem cliffordHeegaardSplitting_genus : cliffordHeegaardSplitting.genus = 1 := (rfl)

@[simp]
theorem cliffordHeegaardSplitting_left :
    cliffordHeegaardSplitting.left =
      {x : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 |
        ‖(x : WithLp 2 (ℂ × ℂ)).fst‖ ≤ ‖(x : WithLp 2 (ℂ × ℂ)).snd‖} :=
  (rfl)

@[simp]
theorem cliffordHeegaardSplitting_right :
    cliffordHeegaardSplitting.right =
      {x : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 |
        ‖(x : WithLp 2 (ℂ × ℂ)).snd‖ ≤ ‖(x : WithLp 2 (ℂ × ℂ)).fst‖} :=
  (rfl)

/-- The two solid tori of {name}`TauCeti.cliffordHeegaardSplitting` meet along the Clifford torus
$`\|z\| = \|w\|`. -/
theorem cliffordHeegaardSplitting_left_inter_right :
    cliffordHeegaardSplitting.left ∩ cliffordHeegaardSplitting.right =
      {x : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 |
        ‖(x : WithLp 2 (ℂ × ℂ)).fst‖ = ‖(x : WithLp 2 (ℂ × ℂ)).snd‖} := by
  rw [cliffordHeegaardSplitting.inter_eq_frontier_left, cliffordHeegaardSplitting_left,
    frontier_setOf_norm_fst_le_norm_snd]

/-- *The $`3`-sphere has a Heegaard splitting of genus one.* The unit sphere of any
four-dimensional real normed space has a Heegaard splitting of genus one, transported from the
splitting of the unit sphere of $`\mathbb{C}^2` into two solid tori. -/
theorem exists_heegaardSplitting_genus_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 4) :
    ∃ s : HeegaardSplitting (sphere (0 : E) 1), s.genus = 1 := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  have h : Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) = Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex, hE]
  exact ⟨cliffordHeegaardSplitting.transHomeomorph (sphereHomeomorphOfFinrankEq h), by simp⟩

end TauCeti
