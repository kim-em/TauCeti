/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine

set_option doc.verso true

/-!
# The exponent in the ampleness criterion for stable maps is at least three

Let $`F` be the identity $`\mathbb{P}^1_k \to \mathbb{P}^1_k` over a field $`k`, with no markings,
and $`L = \mathcal{O}(1)` on the target. The map $`F` is stable, since it contracts no component.
The criterion for stable maps compares stability with ampleness of
$`\omega_{C/k} \otimes F^*(L^{\otimes e})` for exponents $`e \ge 3`. Here
$`\omega_{\mathbb{P}^1/k} = \Omega_{\mathbb{P}^1/k}` has degree $`2g - 2 = -2`, so with $`e = 2` the
class $`\omega \otimes F^* L^{\otimes 2}` has degree $`-2 + 2 = 0` and is not ample (an ample class
on an integral proper curve has positive degree), although $`F` is stable; with $`e = 3` its degree
is $`-2 + 3 = 1 > 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.StableMapsAmpleExponent

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- The class of $`\mathcal{O}(1)` on the projective line. -/
abbrev twistingClassOne : LineBundleClass (projectiveLine k) :=
  LineBundleClass.mk (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1) inferInstance)

/-- The class of $`\omega_{\mathbb{P}^1/k} \otimes F^*(L^{\otimes e})` for the identity $`F` and
$`L = \mathcal{O}(1)`. -/
abbrev stabilityClass (e : ℕ) : LineBundleClass (projectiveLine k) :=
  LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (projectiveLine k)) *
    LineBundleClass.pullback (X := projectiveLine k) (projectiveLineIdPrestableMap k).map
      (twistingClassOne k) ^ e

/-- The class $`\omega_{\mathbb{P}^1/k} \otimes F^*(L^{\otimes e})` has degree $`e - 2`. -/
theorem eulerDegree_stabilityClass (e : ℕ) :
    LineBundleClass.eulerDegree k (stabilityClass k e) = e - 2 := by
  have hid : LineBundleClass.pullback (X := projectiveLine k) (projectiveLineIdPrestableMap k).map
      (twistingClassOne k) = twistingClassOne k := by
    rw [projectiveLineIdPrestableMap_map, LineBundleClass.pullback_id]
  -- `ω_{ℙ¹/k}` has degree `2g - 2 = -2`.
  have hω : LineBundleClass.eulerDegree k
      (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (projectiveLine k))) = -2 := by
    rw [LineBundleClass.eulerDegree_mk, eulerDegree_relativeDifferentials_of_smooth,
      genus_eq_zero]
    norm_num
  rw [stabilityClass, hid]
  simp [hω]
  ring

/-- *With exponent `2` the class `ω ⊗ F^*(L^⊗2)` has degree `0` and is not ample*, although the
identity of `ℙ¹_k` is stable. -/
example : (projectiveLineIdPrestableMap k).IsStableMap ∧
    LineBundleClass.eulerDegree k (stabilityClass k 2) = 0 ∧ ¬ (stabilityClass k 2).IsAmple := by
  refine ⟨StableMapsProjectiveLine.isStableMap_projectiveLineIdPrestableMap,
    by rw [eulerDegree_stabilityClass]; norm_num, fun h ↦ ?_⟩
  -- `ℙ¹_k` is nontrivial (`projectiveLine.nontrivial`), as `IsAmple.eulerDegree_pos` needs.
  have := h.eulerDegree_pos k
  rw [eulerDegree_stabilityClass] at this
  norm_num at this

/-- *With exponent `3` the class `ω ⊗ F^*(L^⊗3)` has positive degree `1`.* -/
example : LineBundleClass.eulerDegree k (stabilityClass k 3) = 1 := by
  rw [eulerDegree_stabilityClass]
  norm_num

end TauCeti.Examples.StableMapsAmpleExponent
