/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.TwistedCoinvariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
public import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Whittaker unit for $`\operatorname{GL}_2`

Let $`K` be a nonarchimedean local field, $`G = \operatorname{GL}_2(K)`,
$`U = \left\{\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}\right\}` the upper-unitriangular subgroup
({name}`TauCeti.upperUnitriangularGroup` of {lean}`Fin 2` and $`K`) and $`e` a continuous
additive character of $`K`,
giving the character $`\theta\left(\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}\right) = e(b)` of
$`U` ({forward}`TauCeti.whittakerCharacter`). The *Whittaker unit* $`I_{\mathrm{unit}}`
({forward}`TauCeti.whittakerUnit`) is the quotient of $`C_c^{\infty}(G, \mathbb{C})` by the span of
the functions $`x \mapsto f(u x) - \theta(u) f(x)`, with $`G` acting by right translation. For a
nontrivial $`e`, Dor shows that it is the unit object of the exotic tensor product of smooth
representations of $`G` (Construction 3.10); that unit property is not proved here.

By the general comparison of twisted coinvariants with compact induction
({name}`TauCeti.twistedCoinvariantsEquiv`), $`I_{\mathrm{unit}}` is isomorphic to
$`c-\operatorname{Ind}_U^G \theta`, the smooth functions $`W` on $`G` with
$`W(u g) = \theta(u) W(g)` and compact support modulo $`U`, the isomorphism sending the class of
$`f` to its Whittaker function $`g \mapsto \int_U \theta(u)^{-1} f(u g) du`
({forward}`TauCeti.whittakerUnitEquiv`). This uses that compact open subgroups of $`U` have
invertible pro-order in $`\mathbb{C}`, as $`\mathbb{C}` has characteristic zero.

## Main definitions

* {forward}`TauCeti.whittakerCharacter` of $`e`: the character
  $`\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \mapsto e(b)` of the upper-unitriangular subgroup.
* {forward}`TauCeti.whittakerUnit` of $`e`: the Whittaker unit $`I_{\mathrm{unit}}`.
* {forward}`TauCeti.whittakerUnitEquiv` applied to e, he, μ and hμ: the isomorphism
  $`I_{\mathrm{unit}} \simeq c-\operatorname{Ind}_U^G \theta`.

## Main results

* {forward}`TauCeti.coe_whittakerCharacter_upperRightHom`:
  $`\theta\left(\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}\right) = e(b)`.
* {forward}`TauCeti.isSmoothCharacter_whittakerCharacter`: $`\theta` is smooth.
* {forward}`TauCeti.whittakerUnitEquiv_mk`, {forward}`TauCeti.whittakerUnitEquiv_mk_apply`: the
  isomorphism sends $`f` to its Whittaker function.

## References

* Gal Dor, _Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)_,
  Forum of Mathematics, Pi 11 (2023), e20, Construction 3.10 and Remark 3.11.
-/

public section

noncomputable section

open Matrix Representation LocallyConstant

namespace TauCeti

section Character

variable {R : Type*} [Ring R] (e : AddChar R Circle)

/-- The *Whittaker character*
$`\theta\left(\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}\right) = e(b)` of the upper-unitriangular
subgroup of $`\operatorname{GL}_2(R)` attached to an additive character {lean}`e` of {lean}`R`. -/
def whittakerCharacter : upperUnitriangularGroup (Fin 2) R →* ℂˣ :=
  Circle.toUnits.comp (e.toMonoidHom.comp UpperUnitriangularGroup.finTwoCoord)

@[simp]
theorem coe_whittakerCharacter_apply (u : upperUnitriangularGroup (Fin 2) R) :
    (whittakerCharacter e u : ℂ) = e (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  simp [whittakerCharacter]

/-- The Whittaker character takes the value $`e(b)` at {lean}`!![1, b; 0, 1]`. -/
theorem coe_whittakerCharacter_upperRightHom (b : R) :
    (whittakerCharacter e ⟨GeneralLinearGroup.upperRightHom b,
      UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup b⟩ : ℂ) = e b := by
  simp

/-- The Whittaker character of a continuous additive character of a nonarchimedean ring is
smooth. -/
theorem isSmoothCharacter_whittakerCharacter [TopologicalSpace R] [IsTopologicalRing R]
    [NonarchimedeanAddGroup R] (he : Continuous e) :
    IsSmoothCharacter (whittakerCharacter e) := by
  refine isSmoothCharacter_iff.2 (Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_)
  have hc : Continuous fun u : upperUnitriangularGroup (Fin 2) R ↦
      ((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 :=
    (Units.continuous_val.comp continuous_subtypeVal).matrix_elem 0 1
  refine Filter.mem_of_superset (hc.continuousAt (x := 1) |>.preimage_mem_nhds
    (by simpa using AddChar.setOf_eq_one_mem_nhds_zero he)) fun u hu ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hu
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj]
  simp [hu]

end Character

section Whittaker

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (e : AddChar K Circle)

/-- The *Whittaker unit* $`I_{\mathrm{unit}}`: the $`\theta`-twisted coinvariant quotient of
$`C_c^{\infty}(\operatorname{GL}_2(K), \mathbb{C})` by the span of the functions
$`x \mapsto f(u x) - \theta(u) f(x)` for $`u` upper unitriangular, with $`\operatorname{GL}_2(K)`
acting by right translation. For nontrivial {lean}`e`, Dor shows that this is the unit of the exotic
product on smooth representations of $`\operatorname{GL}_2(K)` (Construction 3.10); that is not
proved here. -/
abbrev whittakerUnit : Representation ℂ (GL (Fin 2) K)
    (compactlySupported ℂ (GL (Fin 2) K) ℂ ⧸
      (twistedCoinvariantsKer (whittakerCharacter e)).toSubmodule) :=
  twistedCoinvariants (whittakerCharacter e)

/-- *The Whittaker unit is compactly induced*: for a continuous additive character {lean}`e` and a
nonzero Haar measure {lean}`μ` on the upper-unitriangular subgroup $`U`, the integral
$`f \mapsto \left(g \mapsto \int_U \theta(u)^{-1} f(u g) \, d\mu(u)\right)` identifies
$`I_{\mathrm{unit}}` with $`c-\operatorname{Ind}_U^{\operatorname{GL}_2(K)} \theta`. -/
def whittakerUnitEquiv (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0) :
    (whittakerUnit e).Equiv
      (ofLinearCharacter (whittakerCharacter e)).compactInduction.toRepresentation :=
  twistedCoinvariantsEquiv _ (isClosed_upperUnitriangularGroup (Fin 2) K)
    (isSmoothCharacter_whittakerCharacter e he) μ
    (fun _ hU ↦ have := isCompact_iff_compactSpace.mp hU; hasUnitProOrder_of_algebra ℂ) hμ

/-- The class of a test function {lean}`f` is sent to its twisted integral over $`U`. -/
@[simp]
theorem whittakerUnitEquiv_mk (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0)
    (f : compactlySupported ℂ (GL (Fin 2) K) ℂ) :
    whittakerUnitEquiv e he μ hμ (Submodule.Quotient.mk f) =
      twistedIntegral (whittakerCharacter e) (isClosed_upperUnitriangularGroup (Fin 2) K)
        (isSmoothCharacter_whittakerCharacter e he) μ f :=
  twistedCoinvariantsEquiv_mk ..

/-- The class of a test function {lean}`f` is sent to its Whittaker function
$`g \mapsto \int_U \theta(u)^{-1} f(u g) \, d\mu(u)`. -/
theorem whittakerUnitEquiv_mk_apply (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0)
    (f : compactlySupported ℂ (GL (Fin 2) K) ℂ) (g : GL (Fin 2) K) :
    (whittakerUnitEquiv e he μ hμ (Submodule.Quotient.mk f) :
      (ofLinearCharacter (whittakerCharacter e)).coindV
        (upperUnitriangularGroup (Fin 2) K).subtype) g =
      μ.integral (twistedIntegrand (whittakerCharacter e)
        (isClosed_upperUnitriangularGroup (Fin 2) K)
        (isSmoothCharacter_whittakerCharacter e he) f g) := by
  rw [whittakerUnitEquiv_mk, twistedIntegral_apply]

end Whittaker

end TauCeti
