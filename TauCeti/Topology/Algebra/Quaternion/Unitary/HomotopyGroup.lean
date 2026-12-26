/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The third homotopy group of $`\operatorname{SU}(2)`

$`\operatorname{SU}(2)` is the three-sphere, the unit sphere of the quaternions
({name}`TauCeti.specialUnitaryGroupTwoHomeomorphSphere`). Transporting
$`\pi_3(S^3) \cong \mathbb{Z}` ({name}`TauCeti.homotopyGroupSphereQuaternionMulEquiv`) along this
homeomorphism gives $`\pi_3(\operatorname{SU}(2)) \cong \mathbb{Z}` at every base point, and the
homotopy groups of a product give
$`\pi_3(\operatorname{SU}(2) \times \operatorname{SU}(2)) \cong \mathbb{Z}^2`.

## Main definitions

* {forward}`TauCeti.specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt`:
  $`\pi_3(\operatorname{SU}(2), g) \cong \mathbb{Z}` for every $`g`.
* {forward}`TauCeti.specialUnitaryGroupTwoProdHomotopyGroupThreeMulEquiv`:
  $`\pi_3(\operatorname{SU}(2) \times \operatorname{SU}(2), (g, h)) \cong \mathbb{Z}^2` for all $`g`
  and $`h`.
-/

public section

open scoped Topology

namespace TauCeti

/-- *$`\pi_3(\operatorname{SU}(2)) \cong \mathbb{Z}`*, at every base point: $`\operatorname{SU}(2)`
is the three-sphere, the unit sphere of the quaternions. -/
noncomputable def specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    π_ 3 (Matrix.specialUnitaryGroup (Fin 2) ℂ) g ≃* Multiplicative ℤ :=
  (HomotopyGroup.homeomorphMulEquiv specialUnitaryGroupTwoHomeomorphSphere g).trans
    (homotopyGroupSphereQuaternionMulEquiv _)

/-- The isomorphism $`\pi_3(\operatorname{SU}(2)) \cong \mathbb{Z}` transports a class to the unit
quaternions along {name}`TauCeti.specialUnitaryGroupTwoHomeomorphSphere` and applies
{name}`TauCeti.homotopyGroupSphereQuaternionMulEquiv`. -/
theorem specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt_apply
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (a : π_ 3 (Matrix.specialUnitaryGroup (Fin 2) ℂ) g) :
    specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt g a =
      homotopyGroupSphereQuaternionMulEquiv _
        (HomotopyGroup.homeomorphMulEquiv specialUnitaryGroupTwoHomeomorphSphere g a) :=
  (rfl)

/-- *$`\pi_3(\operatorname{SU}(2) \times \operatorname{SU}(2)) \cong \mathbb{Z}^2`*, at every base
point: the homotopy groups of a product are the products of the homotopy groups of the factors
({name}`HomotopyGroup.prodMulEquiv`), and each factor is identified with $`\mathbb{Z}` by
{name}`TauCeti.specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt`. -/
noncomputable def specialUnitaryGroupTwoProdHomotopyGroupThreeMulEquiv
    (g h : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    π_ 3 (Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ) (g, h) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (HomotopyGroup.prodMulEquiv g h).trans
    ((specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt g).prodCongr
      (specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt h))

/-- The isomorphism $`\pi_3(\operatorname{SU}(2) \times \operatorname{SU}(2)) \cong \mathbb{Z}^2` is
computed componentwise: split a class with {name}`HomotopyGroup.prodMulEquiv` and apply
{name}`TauCeti.specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt` to each component. -/
theorem specialUnitaryGroupTwoProdHomotopyGroupThreeMulEquiv_apply
    (g h : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (a : π_ 3 (Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (g, h)) :
    specialUnitaryGroupTwoProdHomotopyGroupThreeMulEquiv g h a =
      (specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt g
          (HomotopyGroup.prodMulEquiv g h a).1,
        specialUnitaryGroupTwoHomotopyGroupThreeMulEquivInt h
          (HomotopyGroup.prodMulEquiv g h a).2) :=
  (rfl)

end TauCeti
