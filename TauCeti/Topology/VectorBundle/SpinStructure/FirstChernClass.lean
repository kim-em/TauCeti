/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Associated.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a $`\operatorname{Spin}^c` structure

The *first Chern class* $`c_1(\mathfrak{s}) \in H^2(X; \mathbb{Z})` of a $`\operatorname{Spin}^c`
structure $`\mathfrak{s}` on a real vector bundle $`E \to X`
({forward}`TauCeti.SpinCStructure.firstChernClass`) is the first Chern class of its determinant line
$`L = P \times_{z^2} \mathbb{C}` ({name}`TauCeti.SpinCStructure.determinantLine`), the Euler class
of the underlying oriented real plane bundle ({name}`TauCeti.lineFirstChernClass`).

It is natural under pullback ({forward}`TauCeti.SpinCStructure.firstChernClass_pullback`): the
determinant line of the pulled-back structure $`f^* \mathfrak{s}` is, fibre by fibre, the
determinant line of $`\mathfrak{s}` at $`f(y)`, through the continuous linear comparison
$`[p, v] \mapsto [p, v]` of associating and pulling back
({name}`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`), so
$`c_1(f^* \mathfrak{s}) = f^* c_1(\mathfrak{s})`.

It depends only on the equivalence class of $`\mathfrak{s}`
({forward}`TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`): an equivalence
$`\varphi : \mathfrak{s} \simeq \mathfrak{t}` of principal $`\operatorname{Spin}^c(n)`-bundles
induces the continuous complex linear isomorphism $`[p, v] \mapsto [\varphi p, v]` of their
determinant lines ({name}`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`).

The determinant model is $`\mathbb{C}`, a type in the lowest universe, and the first Chern class of
a line bundle is defined for a base in the universe of the model fibre, so the base $`X` is a type
in the lowest universe.

## Main definitions

* {forward}`TauCeti.SpinCStructure.firstChernClass`: the first Chern class $`c_1(\mathfrak{s})` of a
  $`\operatorname{Spin}^c` structure.

## Main results

* {forward}`TauCeti.SpinCStructure.firstChernClass_pullback`:
  $`c_1(f^* \mathfrak{s}) = f^* c_1(\mathfrak{s})`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`: equivalent
  $`\operatorname{Spin}^c` structures have the same first Chern class.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* R. C. Kirby, _The topology of 4-manifolds_, Lecture Notes in Mathematics 1374, Springer, 1989,
  Chapter IV.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module

namespace TauCeti

namespace SpinCStructure

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- *The first Chern class of a $`\operatorname{Spin}^c` structure*:
$`c_1(\mathfrak{s}) \in H^2(X; \mathbb{Z})`, the first Chern class of its determinant line. -/
def firstChernClass (s : SpinCStructure F E n) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass (DeterminantModel n) s.determinantLine (DeterminantModel.finrank_eq_one n)

/-- $`c_1(\mathfrak{s})` is the first Chern class of the determinant line of $`\mathfrak{s}`. -/
theorem firstChernClass_def (s : SpinCStructure F E n) :
    s.firstChernClass =
      lineFirstChernClass (DeterminantModel n) s.determinantLine
        (DeterminantModel.finrank_eq_one n) :=
  (rfl)

variable {Y : Type} [TopologicalSpace Y] (s : SpinCStructure F E n) (f : C(Y, X))

/-- *Naturality of the first Chern class*: $`c_1(f^* \mathfrak{s}) = f^* c_1(\mathfrak{s})` for a
continuous map $`f : Y \to X`. -/
theorem firstChernClass_pullback :
    firstChernClass (s.pullback f) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 s.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def,
    lineFirstChernClass_def]
  -- `determinantLine (s.pullback f)` unfolds to `AssociatedBundle _ (f *ᵖ s.P) _` only at
  -- default transparency (`determinantLine` is an abbrev, but `s.pullback` is a def whose
  -- frame bundle is `f *ᵖ s.P`). So `φ` typechecks, and the final step uses `exact`, which
  -- unifies at that transparency, rather than `rw` or `simp`.
  refine complexEulerClass_eq_singularCohomologyMap_of_fiberwise (F := DeterminantModel n)
    (E := s.determinantLine) (F' := DeterminantModel n) (E' := determinantLine (s.pullback f))
    (g := f) (DeterminantModel.finrank_eq_one n) (DeterminantModel.finrank_eq_one n)
    (φ := fun y ↦ AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y) ?_
  have h := (Pullback.continuous_lift (DeterminantModel n) s.determinantLine f).comp
    (AssociatedBundle.pullbackHomeomorph (G := spinCGroup (realCliffordForm n 0) hQn) (P := s.P)
      (F := DeterminantModel n) f).continuous
  refine h.congr fun v ↦ ?_
  rw [Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
  exact (Pullback.lift_mk (F := DeterminantModel n) _ _ _).trans (congrArg (TotalSpace.mk _)
    (AssociatedBundle.pullbackContinuousLinearEquiv_apply f v.proj v.snd).symm)

end SpinCStructure

namespace OrthonormalFrameLift

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- *Equivalent $`\operatorname{Spin}^c` structures have the same first Chern class.* An equivalence
$`\varphi : \mathfrak{s} \simeq \mathfrak{t}` induces the continuous complex linear isomorphism
$`[p, v] \mapsto [\varphi p, v]` of the determinant lines, so
$`c_1(\mathfrak{s}) = c_1(\mathfrak{t})`. -/
theorem Equiv.firstChernClass_eq {s t : SpinCStructure F E n} (φ : s.Equiv t) :
    s.firstChernClass = t.firstChernClass := by
  rw [SpinCStructure.firstChernClass_def, SpinCStructure.firstChernClass_def,
    lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (SpinCStructure.DeterminantModel.finrank_eq_one n)
    (SpinCStructure.DeterminantModel.finrank_eq_one n)
    (φ.toPrincipalBundleEquiv.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ)
      (F := SpinCStructure.DeterminantModel n))

end OrthonormalFrameLift

end TauCeti
