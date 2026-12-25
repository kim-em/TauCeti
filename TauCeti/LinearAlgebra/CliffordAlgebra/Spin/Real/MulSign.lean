/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by the central signs of $`\operatorname{Spin}(n)`

In positive dimension the kernel of the double cover
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)` is the cyclic group of order two, embedded by the
left map inl of {name}`CliffordAlgebra.realCliffordSpinDoubleCoverZero` at $`n`, which sends the
generator to $`-1`. This kernel is central
({name}`CliffordAlgebra.realCliffordSpinDoubleCoverZero_inl_commute`), so multiplication by it is a
homomorphism

$`\mu : \operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)`,
$`(g, \varepsilon) \mapsto g \varepsilon`

({forward}`CliffordAlgebra.realCliffordSpinMulSign`), and it does not change the rotation $`\pi(g)`
of $`g` ({forward}`CliffordAlgebra.spinToSpecialOrthogonal_comp_realCliffordSpinMulSign`). Twisting
a Spin structure by a principal $`\mathbb{Z}/2`-bundle extends its fibre product with the bundle
along $`\mu`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign")}`TauCeti.SpinStructure.twist`);
since every sign squares to one, twisting twice by the same bundle gives back the Spin structure.

## Main definitions

* {forward}`CliffordAlgebra.realCliffordSpinMulSign`: multiplication by the central signs,
  a monoid homomorphism $`\operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)`.

## Main results

* {forward}`CliffordAlgebra.spinToSpecialOrthogonal_comp_realCliffordSpinMulSign`: multiplying by a
  sign does not change the rotation.
* {forward}`CliffordAlgebra.range_realCliffordSpinMulSign_comp_inr_eq_ker`: the signs are the kernel
  of the vector action
  $`\operatorname{Spin}(n) \to \operatorname{SO}(n) \subseteq \operatorname{GL}(\mathbb{R}^n)`.
* {forward}`CliffordAlgebra.realCliffordSpinMulSign_comp_inl`: multiplying by the trivial sign
  changes nothing.
* {forward}`CliffordAlgebra.realCliffordSpinMulSign_comp_inr`: multiplying the identity by a sign is
  the inclusion of the kernel of the double cover.
* {forward}`CliffordAlgebra.realCliffordSpinMulSign_realCliffordSpinMulSign`: multiplying by
  $`\varepsilon` and then by $`\varepsilon'` is multiplying by $`\varepsilon \varepsilon'`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Chapter I, §2
  and Chapter II, §1.
-/

public section

namespace CliffordAlgebra

open TauCeti

variable (n : ℕ) [NeZero n]

/-- *Multiplication by the central signs* of $`\operatorname{Spin}(n)`, a monoid homomorphism
$`\operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)`,
$`(g, \varepsilon) \mapsto g \varepsilon`, where $`\mathbb{Z}/2` is embedded as the kernel
$`\{1, -1\}` of the double cover $`\operatorname{Spin}(n) \to \operatorname{SO}(n)`
({name}`CliffordAlgebra.realCliffordSpinDoubleCoverZero`). It is a homomorphism because the signs
are central. -/
noncomputable def realCliffordSpinMulSign :
    realCliffordSpinGroupZero n × Multiplicative (ZMod 2) →* realCliffordSpinGroupZero n :=
  (MonoidHom.id _).noncommCoprod (realCliffordSpinDoubleCoverZero n).inl fun g ε ↦
    (realCliffordSpinDoubleCoverZero_inl_commute n ε g).symm

@[simp]
theorem realCliffordSpinMulSign_apply (g : realCliffordSpinGroupZero n)
    (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinMulSign n (g, ε) = g * (realCliffordSpinDoubleCoverZero n).inl ε :=
  (rfl)

/-- *Multiplying by a sign does not change the rotation*: $`\pi(g \varepsilon) = \pi(g)`. -/
@[simp]
theorem spinToSpecialOrthogonal_realCliffordSpinMulSign
    (g : realCliffordSpinGroupZero n × Multiplicative (ZMod 2)) :
    spinToSpecialOrthogonal (realCliffordForm n 0) (realCliffordSpinMulSign n g) =
      spinToSpecialOrthogonal (realCliffordForm n 0) g.1 := by
  rw [realCliffordSpinMulSign_apply, map_mul,
    spinToSpecialOrthogonal_realCliffordSpinDoubleCoverZero_inl, mul_one]

/-- Multiplication by the central signs lifts the first projection along the double cover
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)`. -/
theorem spinToSpecialOrthogonal_comp_realCliffordSpinMulSign :
    (spinToSpecialOrthogonal (realCliffordForm n 0)).comp (realCliffordSpinMulSign n) =
      (spinToSpecialOrthogonal (realCliffordForm n 0)).comp (MonoidHom.fst _ _) :=
  MonoidHom.ext (spinToSpecialOrthogonal_realCliffordSpinMulSign n)

/-- Multiplication by the central signs lifts the first projection along the vector action
$`\operatorname{Spin}(n) \to \operatorname{SO}(n) \subseteq \operatorname{GL}(\mathbb{R}^n)`, along
which Spin structures lift the orthonormal frame bundle. -/
theorem subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign :
    (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).comp (realCliffordSpinMulSign n) =
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).comp (MonoidHom.fst _ _) := by
  rw [MonoidHom.comp_assoc, spinToSpecialOrthogonal_comp_realCliffordSpinMulSign,
    MonoidHom.comp_assoc]

/-- Multiplying the identity by a sign is the inclusion of the kernel of
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)`. -/
@[simp]
theorem realCliffordSpinMulSign_comp_inr :
    (realCliffordSpinMulSign n).comp (MonoidHom.inr _ _) =
      (realCliffordSpinDoubleCoverZero n).inl :=
  MonoidHom.ext fun ε ↦ by simp

/-- *The signs are the kernel of the vector action*: the elements $`\mu (1, \varepsilon)` of
$`\operatorname{Spin}(n)` are exactly those acting trivially on $`\mathbb{R}^n` through
$`\operatorname{Spin}(n) \to \operatorname{SO}(n) \subseteq \operatorname{GL}(\mathbb{R}^n)`.
-/
theorem range_realCliffordSpinMulSign_comp_inr_eq_ker :
    ((realCliffordSpinMulSign n).comp (MonoidHom.inr _ _)).range =
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).ker := by
  rw [realCliffordSpinMulSign_comp_inr,
    (realCliffordSpinDoubleCoverZero n).range_inl_eq_ker_rightHom,
    realCliffordSpinDoubleCoverZero_rightHom]
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    OneMemClass.coe_eq_one]

/-- Multiplying by the trivial sign changes nothing: $`\mu (g, 1) = g`. -/
@[simp]
theorem realCliffordSpinMulSign_comp_inl :
    (realCliffordSpinMulSign n).comp (MonoidHom.inl _ _) = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ by simp

/-- Multiplying by the sign {lean}`ε` and then by {lean}`ε'` is multiplying by
$`\varepsilon \varepsilon'`. -/
theorem realCliffordSpinMulSign_realCliffordSpinMulSign (g : realCliffordSpinGroupZero n)
    (ε ε' : Multiplicative (ZMod 2)) :
    realCliffordSpinMulSign n (realCliffordSpinMulSign n (g, ε), ε') =
      realCliffordSpinMulSign n (g, ε * ε') := by
  simp only [realCliffordSpinMulSign_apply, map_mul, mul_assoc]

end CliffordAlgebra
