/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.ZModFour
public import TauCeti.Topology.Algebra.GroupExtension.CohomFp
import scripts.DocRoles

set_option doc.verso true

/-!
# The class of the extension $`\mathbb{Z}/4` in $`H^2(\mathbb{Z}/2, \mathbb{F}_2)`

The extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` of
{module}`TauCeti.GroupTheory.GroupExtension.ZModFour` is an extension of finite discrete groups,
hence a profinite extension of $`\mathbb{Z}/2` by $`\mathbb{Z}/2` inducing the trivial action
({forward}`TauCeti.ProfiniteGroupExtension.zmodFour`). Its class in
$`H^2(\mathbb{Z}/2, \mathbb{F}_2)`, read in Mathlib's continuous cohomology of the trivial
$`\mathbb{F}_2`-representation through {name}`TauCeti.ProfiniteGroupExtension.cohomFpClass`, is
{forward}`TauCeti.zmodFourExtensionClass`. It is nonzero, because the extension has no homomorphic
section at all, let alone a continuous one ({name}`TauCeti.isEmpty_splitting_zmodFourExtension`).

The group $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` is a line, so this nonzero class is the cup square of
the generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)`; that identification is
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CyclicTwo")}`TauCeti.cupFp_cyclicTwoClass_self_eq_zmodFourExtensionClass`
in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CyclicTwo`.

## Main declarations

* {forward}`TauCeti.ProfiniteGroupExtension.zmodFour`: the profinite extension
  $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` of $`\mathbb{Z}/2` by
  $`\mathbb{Z}/2` with the trivial action; its underlying extension is
  {name}`TauCeti.zmodFourExtension`
  ({forward}`TauCeti.ProfiniteGroupExtension.zmodFour_toGroupExtension`).
* {forward}`TauCeti.zmodFourExtensionClass`: *the class of the extension $`\mathbb{Z}/4` in
  $`H^2(\mathbb{Z}/2, \mathbb{F}_2)`*, and {forward}`TauCeti.zmodFourExtensionClass_ne_zero`: it is
  nonzero.

## References

* J.-P. Serre, _Galois Cohomology_, Springer (1997), Chapter I, §4.5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  (3.9.10).
-/

public section

namespace TauCeti

open Multiplicative

-- The extension `ℤ/4` is central, so the action of `ℤ/2` on its kernel `ℤ/2` it induces is the
-- trivial one, `TauCeti.trivialMulDistribMulAction`. A bundled profinite extension carries the
-- action as an instance, so the trivial action is installed locally, exactly as in
-- `TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier`; the class
-- `TauCeti.zmodFourExtensionClass` mentions no action, and is what downstream files consume.
attribute [local instance] trivialMulDistribMulAction

/-- *The extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` as a profinite
extension* of $`\mathbb{Z}/2` by $`\mathbb{Z}/2` inducing the trivial action: its total group
$`\mathbb{Z}/4` is finite and discrete, and abelian, so conjugation on the kernel is trivial. It is
an abbreviation so that its total group and group structure remain definitionally those of
{lean}`Multiplicative (ZMod 4)`, as for {name}`TauCeti.ProfiniteGroupExtension.ofFactorSet`. -/
abbrev ProfiniteGroupExtension.zmodFour :
    ProfiniteGroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) where
  E := Multiplicative (ZMod 4)
  toGroupExtension := zmodFourExtension
  continuous_inl := continuous_of_discreteTopology
  continuous_rightHom := continuous_of_discreteTopology
  inducesAction :=
    (GroupExtension.inducesAction_iff_smul_eq_self
      (le_top.trans_eq Subgroup.center_eq_top.symm)).2 fun _ _ =>
        trivialMulDistribMulAction_smul _ _

/-- The underlying extension of the profinite extension $`\mathbb{Z}/4` is
{name}`TauCeti.zmodFourExtension`. -/
@[simp]
theorem ProfiniteGroupExtension.zmodFour_toGroupExtension :
    ProfiniteGroupExtension.zmodFour.toGroupExtension = zmodFourExtension :=
  (rfl)

/-- *The class of the extension $`\mathbb{Z}/4` in $`H^2(\mathbb{Z}/2, \mathbb{F}_2)`*: the class of
the profinite extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1` in Mathlib's
continuous cohomology of the trivial $`\mathbb{F}_2`-representation of $`\mathbb{Z}/2`. -/
noncomputable def zmodFourExtensionClass : cohomFp 2 (Multiplicative (ZMod 2)) 2 :=
  -- The trivial action of the discrete group `ℤ/2` on the discrete group `ℤ/2` is continuous; its
  -- scalar multiplication is named, because `ℤ/2` also acts on itself by multiplication.
  ProfiniteGroupExtension.zmodFour.cohomFpClass
    (hcont := @ContinuousSMul.mk _ _ (trivialMulDistribMulAction _ _).toMulAction.toSMul _ _
      continuous_of_discreteTopology)
    trivialMulDistribMulAction_smul

theorem zmodFourExtensionClass_def :
    zmodFourExtensionClass =
      ProfiniteGroupExtension.zmodFour.cohomFpClass
        (hcont := @ContinuousSMul.mk _ _ (trivialMulDistribMulAction _ _).toMulAction.toSMul _ _
          continuous_of_discreteTopology)
        trivialMulDistribMulAction_smul :=
  (rfl)

/-- *The class of the extension $`\mathbb{Z}/4` in $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` is nonzero*:
the extension has no homomorphic section. -/
theorem zmodFourExtensionClass_ne_zero : zmodFourExtensionClass ≠ 0 := by
  rw [zmodFourExtensionClass_def, Ne, ProfiniteGroupExtension.cohomFpClass_eq_zero_iff,
    ProfiniteGroupExtension.zmodFour_toGroupExtension]
  rintro ⟨s, -⟩
  exact isEmpty_splitting_zmodFourExtension.elim s

end TauCeti
