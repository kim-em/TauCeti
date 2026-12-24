/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Reversal
import TauCeti.Topology.Homeomorph.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientation reversal of the twisted $`\operatorname{SU}(r)` representation model

The reversal {name}`TauCeti.reverseSwap`, $`(A_j, B_j)_j \mapsto (B_{g+1-j}, A_{g+1-j})_j` inverts
the ordered commutator product, so it exchanges the twisted relation sets
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ g` and
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ⁻¹ g`
({name}`TauCeti.reverseSwap_mem_relationSet_inv_iff`). Being continuous, involutive and equivariant
for simultaneous conjugation, it gives a conjugation-equivariant homeomorphism
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g` and a
homeomorphism of the representation models
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g`, for
every $`\zeta : \mathbb{C}`.

Reversing the orientation of a closed surface replaces the degree $`d` by $`-d`, hence
$`\zeta = \exp(2\pi i d/r)` by $`\zeta^{-1}`; these homeomorphisms compare the representation models
of a surface and of the same surface with the opposite orientation, which the sign conventions for
holonomy around the removed disc distinguish (Wehrheim–Woodward, *Floer field theory for coprime
rank and degree*, Remark 3.3.7). Since $`\zeta^{-1}` is a primitive $`r`-th root of unity whenever
$`\zeta` is, both sides are coprime models together.

## Main definitions

* {forward}`TauCeti.GaugeModuli.relationSetReverse`: the homeomorphism
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g` induced by
  {forward_lean (ns := TauCeti.GaugeModuli)}`reverseSwap`.
* {forward}`TauCeti.GaugeModuli.relationModuliReverse`: the induced homeomorphism
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g`.

## Main results

* {forward}`TauCeti.continuous_reverseSwap`: {forward_lean (ns := TauCeti.GaugeModuli)}`reverseSwap`
  is continuous.
* {forward}`TauCeti.GaugeModuli.relationSetReverse_conjAct_smul`:
  {forward (full := TauCeti.GaugeModuli.relationSetReverse)}`relationSetReverse` is equivariant for
  simultaneous $`\operatorname{SU}(r)`-conjugation.
* {forward}`TauCeti.GaugeModuli.relationModuliReverse_mk`:
  {forward (full := TauCeti.GaugeModuli.relationModuliReverse)}`relationModuliReverse` sends the
  class of a tuple to the class of its reversal.

## References

* Katrin Wehrheim and Chris T. Woodward, _Floer field theory for coprime rank and degree_,
  arXiv:1601.04924, Remark 3.3.7.
-/

public section

open Matrix

namespace TauCeti

/-- The reversal $`(A_j, B_j)_j \mapsto (B_{g+1-j}, A_{g+1-j})_j` of a tuple of pairs in a
topological space is continuous. -/
@[fun_prop]
theorem continuous_reverseSwap {X : Type*} [TopologicalSpace X] {g : ℕ} :
    Continuous (reverseSwap : (Fin g → X × X) → _) :=
  continuous_pi fun j =>
    (continuous_swap.comp (continuous_apply j.rev)).congr fun x => (reverseSwap_apply x j).symm

namespace GaugeModuli

/-- *Orientation reversal of the twisted relation set.* The reversal
$`(A_j, B_j)_j \mapsto (B_{g+1-j}, A_{g+1-j})_j` is a homeomorphism from {lean}`relationSet r ζ g`
onto {lean}`relationSet r ζ⁻¹ g`, for every $`\zeta : \mathbb{C}`. Its inverse is again the
reversal. -/
def relationSetReverse (r : ℕ) (ζ : ℂ) (g : ℕ) : relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g where
  toFun x := ⟨reverseSwap x.val, reverseSwap_mem_relationSet_inv x.property⟩
  invFun y := ⟨reverseSwap y.val, reverseSwap_mem_relationSet_iff.2 y.property⟩
  left_inv x := Subtype.ext (reverseSwap_reverseSwap x.val)
  right_inv y := Subtype.ext (reverseSwap_reverseSwap y.val)
  continuous_toFun := (continuous_reverseSwap.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_reverseSwap.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_relationSetReverse_apply {r : ℕ} {ζ : ℂ} {g : ℕ} (x : relationSet r ζ g) :
    (relationSetReverse r ζ g x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = reverseSwap x.val :=
  (rfl)

@[simp]
theorem coe_relationSetReverse_symm_apply {r : ℕ} {ζ : ℂ} {g : ℕ} (y : relationSet r ζ⁻¹ g) :
    ((relationSetReverse r ζ g).symm y : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = reverseSwap y.val :=
  (rfl)

/-- The orientation reversal of the twisted relation set is equivariant for simultaneous
$`\operatorname{SU}(r)`-conjugation. -/
@[simp]
theorem relationSetReverse_conjAct_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (u : ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (x : relationSet r ζ g) :
    relationSetReverse r ζ g (u • x) = u • relationSetReverse r ζ g x :=
  Subtype.ext (reverseSwap_conjAct_smul u x.val)

/-- The inverse of the orientation reversal of the twisted relation set is equivariant for
simultaneous $`\operatorname{SU}(r)`-conjugation. -/
@[simp]
theorem relationSetReverse_symm_conjAct_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (u : ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (y : relationSet r ζ⁻¹ g) :
    (relationSetReverse r ζ g).symm (u • y) = u • (relationSetReverse r ζ g).symm y :=
  Subtype.ext (reverseSwap_conjAct_smul u y.val)

/-- *Orientation reversal of the representation model.* The reversal
$`(A_j, B_j)_j \mapsto (B_{g+1-j}, A_{g+1-j})_j` descends to a homeomorphism from
{lean}`relationModuli r ζ g` onto {lean}`relationModuli r ζ⁻¹ g`, for every $`\zeta : \mathbb{C}`.
-/
noncomputable def relationModuliReverse (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g :=
  Homeomorph.Quotient.congr (relationSetReverse r ζ g) fun x₁ x₂ => by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact exists_congr fun u => by
      rw [← relationSetReverse_conjAct_smul, (relationSetReverse r ζ g).injective.eq_iff]

/-- {name}`relationModuliReverse` sends the class of a tuple to the class of its reversal. -/
@[simp]
theorem relationModuliReverse_mk {r : ℕ} {ζ : ℂ} {g : ℕ} (x : relationSet r ζ g) :
    relationModuliReverse r ζ g (Quotient.mk _ x) = Quotient.mk _ (relationSetReverse r ζ g x) :=
  Homeomorph.Quotient.congr_mk _ _ x

/-- The inverse of {name}`relationModuliReverse` sends the class of a tuple to the class of its
reversal. -/
@[simp]
theorem relationModuliReverse_symm_mk {r : ℕ} {ζ : ℂ} {g : ℕ} (y : relationSet r ζ⁻¹ g) :
    (relationModuliReverse r ζ g).symm (Quotient.mk _ y) =
      Quotient.mk _ ((relationSetReverse r ζ g).symm y) := by
  rw [Homeomorph.symm_apply_eq, relationModuliReverse_mk, Homeomorph.apply_symm_apply]

end GaugeModuli

end TauCeti
