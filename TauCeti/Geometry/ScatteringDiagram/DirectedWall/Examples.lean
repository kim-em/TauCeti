/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import TauCeti.Algebra.PositiveDegrees.Basis
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.HalfSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Incoming walls with affine supports

A directed wall with supported ray $`w` is incoming when the geometric degree direction $`i(\rho w)`
is a recession direction of its support. Two examples show what this definition does and does not
require. Both use the positive quadrant $`P = \mathbb{N}^2` of $`\mathbb{Z}^2`
({name}`Module.Basis.positiveDegrees` of the standard basis), arbitrary wall spaces, and labels
anywhere in the relevant wall group.

* Take $`\rho = id`, the plane $`\mathbb{R}^2` with lattice $`\mathbb{Z}^2`, the ray $`w = e_1` and
  the normal $`m = e_2^*`. The half-line $`\mathfrak{d} = \mathbb{R}_{\ge0} e_1` and its translate
  $`\mathfrak{d} + 2e_1` are supports of incoming walls (see
  {forward}`TauCeti.DirectedWall.Examples.horizontalHalfLine_two_support_eq_vadd` and
  {forward}`TauCeti.DirectedWall.Examples.incoming_horizontalHalfLine`), since translation does not
  change the recession cone. Yet $`e_1 \in \mathfrak{d}` and $`e_1 \notin \mathfrak{d} + 2e_1`
  ({forward}`TauCeti.DirectedWall.Examples.geometricDirection_mem_horizontalHalfLine_zero`,
  {forward}`TauCeti.DirectedWall.Examples.geometricDirection_notMem_horizontalHalfLine_two`).
  Incomingness is a condition on the recession cone of the support, not on whether the support
  contains the direction.
* Take $`\rho(a, b) = a` to $`\mathbb{Z}`, with $`\mathbb{R}` as the spatial space. The degree
  $`(0, 1)` has zero geometric direction, so every wall on its ray is incoming
  ({name}`TauCeti.DirectedWall.incoming_of_int`). This includes the walls whose support is the
  single point $`\{c\}`, the hyperplanes of the normal $`id : \mathbb{Z} \to \mathbb{Z}`
  ({forward}`TauCeti.DirectedWall.Examples.pointWall_support`,
  {forward}`TauCeti.DirectedWall.Examples.incoming_pointWall`).

The walls are {name}`TauCeti.DirectedWall.ofAffineHyperplane` and its half-space cuts
{name}`TauCeti.DirectedWall.cutHalfSpace`. The directed walls and their incomingness follow T.
Mandel, _Scattering diagrams, theta functions, and refined tropical curve counts_,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2.2 (Definition 2.2 and Remark 2.3), with
affine supports, alongside M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for
cluster algebras*, [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2).

Adapted from [Mei/Geometry/ScatteringDiagram/DirectedWall/Examples.lean][Examples] in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
[89e818a8131530bb5a695081c1a5b01653ff6fea][Mei-89e818a] (Apache 2.0, original copyright 2026 Mei
contributors, original author Claude).

[Examples]: https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8131530bb5a695081c1a5b01653ff6fea/Mei/Geometry/ScatteringDiagram/DirectedWall/Examples.lean
[Mei-89e818a]: https://github.com/yuma-mizuno-lean/Mei/tree/89e818a8131530bb5a695081c1a5b01653ff6fea
-/

public section

noncomputable section

namespace TauCeti.DirectedWall.Examples

open TauCeti.Toric
open scoped Pointwise

/-- The positive quadrant `ℕ²` of `ℤ²`, with coordinate-sum degree. -/
local notation "ℕ²" => Module.Basis.positiveDegrees (Module.Basis.finTwoProd ℤ)

/-- The supported ray through $`e_1 = (1, 0)` in the positive quadrant $`\mathbb{N}^2`. -/
def horizontalRay : SupportedRay ℕ² :=
  SupportedRay.ofMem (1, 0)
    (((Module.Basis.finTwoProd ℤ).mem_positiveDegrees_monoid (1, 0)).mpr
      fun j => by fin_cases j <;> simp)
    (isPrimitive_def.mpr ⟨LinearMap.fst ℤ ℤ ℤ, rfl⟩)

/-- The generator of {name}`horizontalRay` is $`(1, 0)`. -/
@[simp]
theorem horizontalRay_generator : horizontalRay.generator = (1, 0) := by
  simp [horizontalRay]

/-- The supported ray through $`e_2 = (0, 1)` in the positive quadrant $`\mathbb{N}^2`. -/
def verticalRay : SupportedRay ℕ² :=
  SupportedRay.ofMem (0, 1)
    (((Module.Basis.finTwoProd ℤ).mem_positiveDegrees_monoid (0, 1)).mpr
      fun j => by fin_cases j <;> simp)
    (isPrimitive_def.mpr ⟨LinearMap.snd ℤ ℤ ℤ, rfl⟩)

/-- The generator of {name}`verticalRay` is $`(0, 1)`. -/
@[simp]
theorem verticalRay_generator : verticalRay.generator = (0, 1) := by
  simp [verticalRay]

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {ℒ : ℤ × ℤ → Submodule R L} [GradedLieAlgebra ℒ] [IsPositiveGrading ℕ² ℒ]

section HalfLine

variable {H : DirectedWallSpaces (AddMonoidHom.id (ℤ × ℤ)) ℒ}
  (g : (H.restrictScalars ℚ).wallGroup ℕ² horizontalRay (AddMonoidHom.snd ℤ ℤ))

/-- The horizontal axis $`\{y = 0\}` of $`\mathbb{R}^2` as a wall on the ray $`e_1`, with normal
$`e_2^*`. -/
def horizontalAxis :
    DirectedWall (d := ℕ²)
      (isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom) H :=
  ofAffineHyperplane (isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom) H
    (AddMonoidHom.snd ℤ ℤ)
    (fun he => by simpa using DFunLike.congr_fun he (0, 1)) 0 horizontalRay (by simp) g

/-- The ray of {name}`horizontalAxis`. -/
@[simp] theorem horizontalAxis_ray :
    (horizontalAxis g).ray = horizontalRay := by simp [horizontalAxis]

/-- The normal of {name}`horizontalAxis`. -/
@[simp] theorem horizontalAxis_normal :
    (horizontalAxis g).normal = AddMonoidHom.snd ℤ ℤ := by simp [horizontalAxis]

/-- The label of {name}`horizontalAxis`. -/
@[simp] theorem horizontalAxis_label :
    (horizontalAxis g).label = g := by simp [horizontalAxis]

/-- The horizontal axis is the set of points with vanishing second coordinate. -/
@[simp]
theorem horizontalAxis_support : (horizontalAxis g).support = {x | x.2 = 0} := by
  simp [horizontalAxis]

/-- The half-line {lean}`{p : ℝ × ℝ | ∃ t, a ≤ t ∧ (t, 0) = p}` of the horizontal axis, as a wall on
the ray $`e_1` with normal $`e_2^*`: the horizontal axis cut by the half-plane $`\{a \le x\}`. -/
def horizontalHalfLine (a : ℝ) :
    DirectedWall (d := ℕ²)
      (isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom) H :=
  (horizontalAxis g).cutHalfSpace (AddMonoidHom.fst ℤ ℤ) a
    ⟨(a + 1, 0), by simp [horizontalAxis_support], by simp⟩

/-- The ray of {name}`horizontalHalfLine`. -/
@[simp] theorem horizontalHalfLine_ray (a : ℝ) :
    (horizontalHalfLine g a).ray = horizontalRay := by simp [horizontalHalfLine]

/-- The normal of {name}`horizontalHalfLine`. -/
@[simp] theorem horizontalHalfLine_normal (a : ℝ) :
    (horizontalHalfLine g a).normal = AddMonoidHom.snd ℤ ℤ := by simp [horizontalHalfLine]

/-- The label of {name}`horizontalHalfLine`. -/
@[simp] theorem horizontalHalfLine_label (a : ℝ) :
    (horizontalHalfLine g a).label = g := by simp [horizontalHalfLine]

/-- The half-line wall is supported on {lean}`{p : ℝ × ℝ | ∃ t, a ≤ t ∧ (t, 0) = p}`. -/
@[simp]
theorem horizontalHalfLine_support (a : ℝ) :
    (horizontalHalfLine g a).support = (fun t : ℝ => (t, (0 : ℝ))) '' Set.Ici a := by
  ext ⟨x, y⟩
  simp only [horizontalHalfLine, cutHalfSpace_support, horizontalAxis_support,
    IsIntegralLattice.realCharacter_fst, Set.mem_inter_iff, Set.mem_ofPred_eq,
    LinearMap.fst_apply, Set.mem_image, Set.mem_Ici, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨x, hx, rfl, hy.symm⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, ht⟩

/-- The half-line starting at $`2e_1` is the translate $`\mathfrak{d} + 2e_1` of
$`\mathfrak{d} = \mathbb{R}_{\ge0} e_1`. -/
theorem horizontalHalfLine_two_support_eq_vadd :
    (horizontalHalfLine g 2).support =
      ((2 : ℝ), (0 : ℝ)) +ᵥ (horizontalHalfLine g 0).support := by
  have hi : Set.Ici (2 : ℝ) = (fun t => 2 + t) '' Set.Ici 0 := by
    rw [Set.image_const_add_Ici, add_zero]
  rw [horizontalHalfLine_support, horizontalHalfLine_support, hi, ← Set.image_vadd,
    Set.image_image, Set.image_image]
  simp [vadd_eq_add]

/-- Every half-line wall {lean}`{(t, 0) | a ≤ t}` on the ray $`e_1` is incoming: the cut of the
incoming horizontal axis by $`\{a \le x\}` is incoming since $`e_1\cdot(e_1) = 1 \ge 0`. In
particular both $`\mathfrak{d} = \mathbb{R}_{\ge0} e_1` and its translate $`\mathfrak{d} + 2e_1` are
incoming.
-/
theorem incoming_horizontalHalfLine (a : ℝ) : (horizontalHalfLine g a).Incoming :=
  ((horizontalAxis g).incoming_cutHalfSpace_iff _ a _ (incoming_ofAffineHyperplane ..)).mpr
    (by simp [horizontalAxis])

/-- The geometric degree direction $`e_1` of the ray lies in the support
$`\mathfrak{d} = \mathbb{R}_{\ge0} e_1`. -/
theorem geometricDirection_mem_horizontalHalfLine_zero :
    (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)
        ((horizontalHalfLine g 0).ray.generator) ∈ (horizontalHalfLine g 0).support := by
  rw [horizontalHalfLine_support]
  exact ⟨1, zero_le_one, by simp [horizontalHalfLine, horizontalAxis]⟩

/-- The geometric degree direction $`e_1` of the ray does not lie in the translated support
$`\mathfrak{d} + 2e_1`, although that wall is incoming. -/
theorem geometricDirection_notMem_horizontalHalfLine_two :
    (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)
        ((horizontalHalfLine g 2).ray.generator) ∉ (horizontalHalfLine g 2).support := by
  rw [horizontalHalfLine_support]
  rintro ⟨t, ht, he⟩
  simp only [horizontalHalfLine, horizontalAxis, cutHalfSpace_ray, ofAffineHyperplane_ray,
    horizontalRay_generator] at he
  have he₁ : t = 1 := by simpa using congrArg Prod.fst he
  linarith [Set.mem_Ici.mp ht]

end HalfLine

section ZeroDirection

variable {H : DirectedWallSpaces (AddMonoidHom.fst ℤ ℤ) ℒ}

variable (g : (H.restrictScalars ℚ).wallGroup ℕ² verticalRay (AddMonoidHom.id ℤ)) (c : ℝ)

/-- The wall on the ray of $`(0, 1)` supported on the hyperplane $`\{c\}` of $`\mathbb{R}` cut out
by the normal $`id : \mathbb{Z} \to \mathbb{Z}`. -/
def pointWall : DirectedWall (d := ℕ²) isIntegralLattice_castAddHom H :=
  ofAffineHyperplane isIntegralLattice_castAddHom H (AddMonoidHom.id ℤ)
    (fun he => by simpa using DFunLike.congr_fun he 1) c verticalRay (by simp) g

/-- The ray of {name}`pointWall`. -/
@[simp] theorem pointWall_ray :
    (pointWall g c).ray = verticalRay := by simp [pointWall]

/-- The normal of {name}`pointWall`. -/
@[simp] theorem pointWall_normal :
    (pointWall g c).normal = AddMonoidHom.id ℤ := by simp [pointWall]

/-- The label of {name}`pointWall`. -/
@[simp] theorem pointWall_label :
    (pointWall g c).label = g := by simp [pointWall]

/-- The wall {name}`pointWall` is supported on the single point {lean}`c`. -/
@[simp]
theorem pointWall_support : (pointWall g c).support = {c} := by
  ext x
  simp [pointWall]

/-- The point wall is incoming, because its degree $`(0, 1)` has zero geometric direction. -/
theorem incoming_pointWall : (pointWall g c).Incoming :=
  (pointWall g c).incoming_of_int

end ZeroDirection

end TauCeti.DirectedWall.Examples
