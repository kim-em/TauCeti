/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.Polarization.CliffordAction
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.End
import Mathlib.Algebra.Central.End
import scripts.DocRoles

set_option doc.verso true

/-!
# The Spin-group representation on the exterior model

This file restricts the Fock action of a Clifford algebra to its Spin group and to its even
subalgebra, and proves, when the first isotropic summand is finite free, that the underlying
Clifford action generates every endomorphism of the exterior model.

The Spin group lies inside the even subalgebra ({name}`spinGroup.mem_even`), so the Spin
representation factors through the even Clifford action {forward}`TauCeti.evenSpinAction` along the
inclusion {name}`CliffordAlgebra.spinGroupToEven`. That factorization holds over any commutative
ring.

For a finite-dimensional polarized quadratic space over a field of characteristic other than two,
how much of the endomorphism algebra the even action reaches is exactly what distinguishes the two
parities of the ambient dimension: in _positive_ even dimension it splits off the two half-spin
blocks, while in odd dimension it is still everything. Dimension zero is the degenerate exception to
the even description, $`W` being $`\bot` there, so that $`S = K` is one-dimensional, the odd block
is zero and the even action is again onto. These parity comparisons are proved elsewhere; this file
proves the factorization, the surjectivity of the full Clifford action and the resulting description
of the action of central Clifford elements by scalars.

## Main definitions and results

* {forward}`TauCeti.spinRep` and {forward}`TauCeti.pinRep` are the representations of
  $`\operatorname{spinGroup}(Q)` and $`\operatorname{pinGroup}(Q)` on the exterior model.
* {name}`CliffordAlgebra.spinGroupToEven` is the inclusion of the Spin group into the even Clifford
  subalgebra and {forward}`TauCeti.evenSpinAction` is the Fock action restricted to that subalgebra,
  through which the Spin representation factors by
  {forward}`TauCeti.spinRep_eq_evenSpinAction_comp`.
* {forward}`TauCeti.spinAction_surjective` identifies the Fock action as onto the full endomorphism
  algebra when the first isotropic summand is finite free.
* {forward}`TauCeti.exists_spinAction_eq_algebraMap_of_mem_center`: under the same hypothesis, the
  Fock action sends central Clifford elements to scalars.
-/

public section

namespace TauCeti

universe u v

variable {K : Type u} [CommRing K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- The representation of the Spin group obtained by restricting its Clifford-algebra action on
the exterior algebra of the first isotropic summand. -/
noncomputable def spinRep (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    Representation K (spinGroup Q) (ExteriorAlgebra K P.W) :=
  (spinAction Q P).toRingHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra Q)).comp spinGroup.toUnits)

/-- A Spin-group element acts through its underlying Clifford-algebra element. -/
@[simp]
theorem spinRep_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q) (g : spinGroup Q) :
    spinRep Q P g = spinAction Q P g := by
  simp [spinRep]

/-- The representation of the Pin group obtained by restricting its Clifford-algebra action on
the exterior algebra of the first isotropic summand. -/
noncomputable def pinRep (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    Representation K (pinGroup Q) (ExteriorAlgebra K P.W) :=
  (spinAction Q P).toRingHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra Q)).comp pinGroup.toUnits)

/-- A Pin-group element acts through its underlying Clifford-algebra element. -/
@[simp]
theorem pinRep_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q) (g : pinGroup Q) :
    pinRep Q P g = spinAction Q P g := by
  simp [pinRep]

/-- *The action of the even Clifford subalgebra on the spinor module* $`S = \bigwedge^{\bullet} W`,
the Fock action restricted along the inclusion of {lean}`CliffordAlgebra.even Q`.

This is the algebra through which the Spin representation acts, {lean}`spinGroup Q` being contained
in the even subalgebra; the half-spin actions of
{name (scope := "TauCeti.RepresentationTheory.Spin.HalfSpin.Basic")}`TauCeti.spinPlusAction` and
{name (scope := "TauCeti.RepresentationTheory.Spin.HalfSpin.Basic")}`TauCeti.spinMinusAction` are
its two blocks in even dimension. -/
noncomputable def evenSpinAction (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (ExteriorAlgebra K P.W) :=
  (spinAction Q P).comp (CliffordAlgebra.even Q).val

/-- An even Clifford element acts on the spinor module by the Fock action. -/
@[simp]
theorem evenSpinAction_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q)
    (x : CliffordAlgebra.even Q) : evenSpinAction Q P x = spinAction Q P x :=
  (rfl)

/-- *The Spin representation factors through the even Clifford action* along the inclusion
{name}`CliffordAlgebra.spinGroupToEven` of the Spin group into the even subalgebra. -/
theorem spinRep_eq_evenSpinAction_comp (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    spinRep Q P =
      (evenSpinAction Q P : CliffordAlgebra.even Q →* Module.End K (ExteriorAlgebra K P.W)).comp
        (CliffordAlgebra.spinGroupToEven Q) :=
  MonoidHom.ext fun g ↦ by simp

/-- When the first isotropic summand is finite free, the Fock action of a Clifford algebra on its
exterior model is onto the full endomorphism algebra. -/
theorem spinAction_surjective {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [Module.Free K P.W] [Module.Finite K P.W] :
    Function.Surjective (spinAction Q P) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← ExteriorAlgebra.creation_contraction_adjoin_eq_top (K := K) (W := P.W)]
  apply Algebra.adjoin_le
  rintro f (⟨x, rfl⟩ | ⟨d, rfl⟩)
  · apply (spinAction Q P).mem_range.mpr
    refine ⟨CliffordAlgebra.ι Q (x : V), ?_⟩
    apply LinearMap.ext
    intro s
    exact spinAction_ι_wedge P x s
  · obtain ⟨y, rfl⟩ := P.pairingEquiv.surjective d
    apply (spinAction Q P).mem_range.mpr
    refine ⟨CliffordAlgebra.ι Q (y : V), ?_⟩
    apply LinearMap.ext
    intro s
    exact spinAction_ι_contract P y s

/-- *The Fock action sends central Clifford elements to scalars* when the first isotropic summand is
finite free: a central element {lean}`x` of the Clifford algebra acts on $`\bigwedge^{\bullet} W` as
multiplication by some $`a : K`. This applies in particular to the volume element in odd dimension.
-/
theorem exists_spinAction_eq_algebraMap_of_mem_center {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) [Module.Free K P.W] [Module.Finite K P.W] {x : CliffordAlgebra Q}
    (hx : x ∈ Subalgebra.center K (CliffordAlgebra Q)) :
    ∃ a : K, spinAction Q P x = algebraMap K (Module.End K (ExteriorAlgebra K P.W)) a :=
  -- The Fock action is onto, so it maps the centre into the centre of `Module.End K (⋀·W)`,
  -- which consists of the scalars.
  (Algebra.IsCentral.mem_center_iff K).1
    (Subalgebra.map_center_le_center (spinAction_surjective P) ⟨x, hx, rfl⟩)

end TauCeti
