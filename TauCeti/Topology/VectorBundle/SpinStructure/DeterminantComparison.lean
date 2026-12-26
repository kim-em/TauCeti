/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.OfSpin
public import TauCeti.Topology.VectorBundle.SpinStructure.Reflection.Basic
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines under Spin structures and orientation reversal

The first Chern class $`c_1(\mathfrak{s})` of a $`\mathrm{Spin}^c` structure $`\mathfrak{s}` is that
of its determinant line $`L = P \times_{\det} \mathbb{C}`
({name}`TauCeti.SpinCStructure.firstChernClass`). This file compares determinant lines in two
situations.

* *Spin structures.* The $`\mathrm{Spin}^c` structure {name}`TauCeti.SpinStructure.toSpinC` of $`s`
  induced by a Spin structure $`s` has determinant line with the nowhere-vanishing continuous
  section $`x \mapsto [[p, 1], 1]` ({name}`TauCeti.SpinStructure.determinantLineSection`), so $`c_1`
  of {name}`TauCeti.SpinStructure.toSpinC` of $`s` is $`0`
  ({forward}`TauCeti.SpinStructure.firstChernClass_toSpinC`).
* *Orientation changes.* The $`\mathrm{Spin}^c` structure $`\mathfrak{s}` precomposed with $`f`,
  whose frames are those of $`\mathfrak{s}` precomposed with an isometry $`f` of $`\mathbb{R}^n`,
  has principal bundle $`P \times_\sigma \mathrm{Spin}^c(n)` for the automorphism
  $`\sigma : [g, z] \mapsto [f^{-1} g, z]` of $`\mathrm{Spin}^c(n)`. Since
  $`\det \circ \sigma = \det`, the map $`[p, z] \mapsto [[p, 1], z]` is a well-defined continuous
  fibrewise isomorphism of determinant lines, so $`c_1` of
  {name}`TauCeti.SpinCStructure.precompIsometry` of $`\mathfrak{s}` and $`f` equals
  $`c_1(\mathfrak{s})` ({forward}`TauCeti.SpinCStructure.firstChernClass_precompIsometry`). In
  particular the orientation reversal has the same first Chern class
  ({forward}`TauCeti.SpinCStructure.firstChernClass_reverse`).

## Main results

* {forward}`TauCeti.SpinStructure.firstChernClass_toSpinC`: $`c_1` of
  {name}`TauCeti.SpinStructure.toSpinC` of $`s` is $`0`.
* {forward}`TauCeti.SpinCStructure.firstChernClass_precompIsometry`: $`c_1` of
  {name}`TauCeti.SpinCStructure.precompIsometry` of $`\mathfrak{s}` and $`f` equals
  $`c_1(\mathfrak{s})`.
* {forward}`TauCeti.SpinCStructure.firstChernClass_reverse`: $`c_1` of
  {name}`TauCeti.SpinCStructure.reverse` of $`\mathfrak{s}` equals $`c_1(\mathfrak{s})`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite CliffordAlgebra

namespace TauCeti

variable {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} [NeZero n]

/-- *The determinant class of a Spin structure vanishes*: the $`\mathrm{Spin}^c` structure induced
by a Spin structure has first Chern class $`0`, since its determinant line has the nowhere-vanishing
continuous section $`x \mapsto [[p, 1], 1]` ({name}`TauCeti.SpinStructure.determinantLineSection`).
-/
@[simp]
theorem SpinStructure.firstChernClass_toSpinC (s : SpinStructure F E n) :
    s.toSpinC.firstChernClass = 0 := by
  rw [SpinCStructure.firstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_zero_of_forall_ne_zero _ _ _ s.continuous_determinantLineSection
    s.determinantLineSection_ne_zero

namespace SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
  (s : SpinCStructure F E n)

/-- The automorphism $`\sigma : [g, z] \mapsto [f^{-1} g, z]` of $`\mathrm{Spin}^c(n)` does not
change the action on the determinant model, since $`\det \circ \sigma = \det`. -/
private theorem precompIsometryHom_smul (g : spinCGroup (realCliffordForm n 0) hQ)
    (w : DeterminantModel n) : g • w = precompIsometryHom f g • w :=
  DeterminantModel.toComplex.injective (by
    rw [DeterminantModel.toComplex_smul, DeterminantModel.toComplex_smul,
      QuadraticMap.Isometry.det_spinCGroupMap])

/-- The comparison $`[p, z] \mapsto [[p, 1], z]` from the determinant line of {lean}`s` to that of
{lean}`s.precompIsometry f`, at a fibre: the inverse of the identification
{name}`PrincipalBundle.Extend.associatedContinuousLinearEquiv` of associated bundles of an extended
principal bundle. -/
private def determinantLinePrecompEquiv (x : X) :
    s.determinantLine x ≃L[ℂ] (s.precompIsometry f).determinantLine x :=
  (PrincipalBundle.Extend.associatedContinuousLinearEquiv ℂ (P := s.P) (precompIsometryHom f)
    (continuous_precompIsometryHom f) (precompIsometryHom_smul f) x).symm

/-- *The first Chern class is unchanged by precomposing with an isometry*: for an isometry {lean}`f`
of $`\mathbb{R}^n`,
{lean}`(s.precompIsometry f).firstChernClass = s.firstChernClass`. The automorphism
$`[g, z] \mapsto [f^{-1} g, z]` of $`\mathrm{Spin}^c(n)` through which {lean}`s.precompIsometry f`
is built preserves the determinant character, so $`[p, z] \mapsto [[p, 1], z]` is a continuous
fibrewise isomorphism of determinant lines. -/
@[simp]
theorem firstChernClass_precompIsometry :
    (s.precompIsometry f).firstChernClass = s.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  refine (complexEulerClass_eq_of_fiberwise (DeterminantModel.finrank_eq_one n)
    (DeterminantModel.finrank_eq_one n) (φ := determinantLinePrecompEquiv f s) ?_).symm
  exact PrincipalBundle.Extend.continuous_associatedContinuousLinearEquiv_symm (P := s.P)
    (precompIsometryHom f) (continuous_precompIsometryHom f)
    (precompIsometryHom_smul f)

/-- *Orientation reversal does not change the first Chern class*: $`c_1` of {lean}`s.reverse` equals
$`c_1(s)`. -/
theorem firstChernClass_reverse : s.reverse.firstChernClass = s.firstChernClass :=
  firstChernClass_precompIsometry _ s

end SpinCStructure

end TauCeti
