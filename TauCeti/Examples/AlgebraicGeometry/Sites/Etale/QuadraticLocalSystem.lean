/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ModuleSheaf.Stalk
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.Galois.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# A nonconstant finite lisse $`\mathbb{Z}/3` sheaf on $`\operatorname{Spec} \mathbb{R}`

The quadratic character of $`\operatorname{Gal}(\mathbb{C}/\mathbb{R})`, through which complex
conjugation acts by $`-1`, makes $`\mathbb{Z}/3` a representation of
$`\operatorname{Gal}(\mathbb{C}/\mathbb{R})`
({forward}`TauCeti.Examples.QuadraticLocalSystem.signRepresentation`). The corresponding étale sheaf
of $`\mathbb{Z}/3`-modules on $`\operatorname{Spec} \mathbb{R}`
({forward}`TauCeti.Examples.QuadraticLocalSystem.quadraticLocalSystem`, an instance of
{name}`TauCeti.FiniteEtaleScheme.galoisModuleSheaf`) is finite lisse, because the cover
$`\operatorname{Spec} \mathbb{C} \longrightarrow \operatorname{Spec} \mathbb{R}` is finite étale and
surjective. It is not constant ({name}`TauCeti.FiniteEtaleScheme.not_isConstant_galoisModuleSheaf`):
its sections over $`\operatorname{Spec} \mathbb{R}` are the invariants, which vanish
({forward}`TauCeti.Examples.QuadraticLocalSystem.invariants_signRepresentation`), since a vector
fixed by complex conjugation equals its negative and $`2` is invertible in $`\mathbb{Z}/3`, so a
constant such sheaf would be zero, while it is nonzero.

Its stalk at the geometric point
$`\operatorname{Spec} \mathbb{C} \longrightarrow \operatorname{Spec} \mathbb{R}` is $`\mathbb{Z}/3`
({forward}`TauCeti.Examples.QuadraticLocalSystem.etaleStalkQuadraticLocalSystemEquiv`), and complex
conjugation, the nontrivial automorphism of this geometric point, acts on it by $`-1`
({forward}`TauCeti.Examples.QuadraticLocalSystem.galoisStalkMap_conjAe_quadraticLocalSystem`).

## Main results

* {forward}`TauCeti.Examples.QuadraticLocalSystem.isFiniteLisse_quadraticLocalSystem`: the sheaf is
  finite lisse.
* {forward}`TauCeti.Examples.QuadraticLocalSystem.not_isConstant_quadraticLocalSystem`: the sheaf is
  not constant.
* {forward}`TauCeti.Examples.QuadraticLocalSystem.etaleStalkQuadraticLocalSystemEquiv` and
  {forward}`TauCeti.Examples.QuadraticLocalSystem.galoisStalkMap_conjAe_quadraticLocalSystem`: the
  stalk at $`\operatorname{Spec} \mathbb{C}` is $`\mathbb{Z}/3`, with complex conjugation acting by
  $`-1`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry FintypeCatDiscrete Complex
  TauCeti.FiniteEtaleScheme ContAction

namespace TauCeti.Examples.QuadraticLocalSystem

/-- The quadratic character of $`\operatorname{Gal}(\mathbb{C}/\mathbb{R})` as a representation on
$`\mathbb{Z}/3`: the identity acts trivially and complex conjugation acts by $`-1`. -/
noncomputable def signRepresentation : Representation (ZMod 3) Gal(ℂ/ℝ) (ZMod 3) :=
  (DistribMulAction.toModuleEnd (ZMod 3) (ZMod 3)).comp
    (Algebra.IsQuadraticExtension.quadraticCharacter ℝ ℂ)

/-- Complex conjugation acts on {name}`signRepresentation` by $`-1`. -/
theorem signRepresentation_conjAe (m : ZMod 3) : signRepresentation conjAe m = -m := by
  simp [signRepresentation,
    (Algebra.IsQuadraticExtension.quadraticCharacter_eq_neg_one_iff ℝ ℂ).2 TauCeti.conjAe_ne_one]

/-- The étale sheaf of $`\mathbb{Z}/3`-modules on $`\operatorname{Spec} \mathbb{R}` given by the
quadratic character of $`\operatorname{Gal}(\mathbb{C}/\mathbb{R})`. -/
noncomputable def quadraticLocalSystem :
    Sheaf (Scheme.smallEtaleTopology (Spec (.of ℝ))) (ModuleCat.{0} (ZMod 3)) :=
  galoisModuleSheaf ℝ ℂ signRepresentation

/-- *The quadratic local system is finite lisse.* It becomes constant on the finite étale
cover $`\operatorname{Spec} \mathbb{C} \longrightarrow \operatorname{Spec} \mathbb{R}`. -/
theorem isFiniteLisse_quadraticLocalSystem : quadraticLocalSystem.IsFiniteLisse :=
  isFiniteLisse_galoisModuleSheaf ℝ ℂ _

/-- {name}`signRepresentation` has no nonzero invariants: an invariant element equals its negative,
and $`2` is invertible in $`\mathbb{Z}/3`. -/
theorem invariants_signRepresentation : Representation.invariants signRepresentation = ⊥ := by
  have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
  refine (Submodule.eq_bot_iff _).2 fun m hm ↦ key m ?_
  exact (signRepresentation_conjAe m).symm.trans ((Representation.mem_invariants _ m).1 hm conjAe)

/-- *The quadratic local system is not constant.* It has no nonzero sections over
$`\operatorname{Spec} \mathbb{R}`, since {name}`signRepresentation` has no nonzero fixed vector, but
it is nonzero. -/
theorem not_isConstant_quadraticLocalSystem :
    ¬ quadraticLocalSystem.IsConstant (Scheme.smallEtaleTopology (Spec (.of ℝ))) :=
  not_isConstant_galoisModuleSheaf _ invariants_signRepresentation

/-- *The stalk of the quadratic local system at $`\operatorname{Spec} \mathbb{C}` is
$`\mathbb{Z}/3`.* -/
noncomputable def etaleStalkQuadraticLocalSystemEquiv :
    (TauCeti.AlgebraicGeometry.Scheme.etaleStalk (ZMod 3)
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).obj quadraticLocalSystem ≃ₗ[ZMod 3]
        ZMod 3 :=
  etaleStalkGaloisModuleSheafEquiv ℝ ℂ signRepresentation

/-- *Complex conjugation acts by $`-1` on the stalk at $`\operatorname{Spec} \mathbb{C}`* of the
quadratic local system. -/
theorem galoisStalkMap_conjAe_quadraticLocalSystem
    (x : (TauCeti.AlgebraicGeometry.Scheme.etaleStalk (ZMod 3)
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).obj quadraticLocalSystem) :
    (TauCeti.AlgebraicGeometry.Scheme.galoisStalkMap ℝ ℂ (ModuleCat.{0} (ZMod 3)) conjAe).app
      quadraticLocalSystem x = -x := by
  apply etaleStalkQuadraticLocalSystemEquiv.injective
  rw [map_neg]
  exact (etaleStalkGaloisModuleSheafEquiv_galoisStalkMap ℝ ℂ signRepresentation conjAe x).trans
    (signRepresentation_conjAe _)

end TauCeti.Examples.QuadraticLocalSystem
