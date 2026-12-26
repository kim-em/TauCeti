/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.IntegralClosure.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral closures in Galois fixed fields

For a Galois subgroup $`H \le \operatorname{Gal}(L/K)` and a subring or base ring $`A` acting on
$`L` through $`K`, the $`H`-fixed subalgebra $`\operatorname{integralClosure}(A, L)^H` is isomorphic
as an $`A`-algebra to {name}`integralClosure` of $`A` in {name}`IntermediateField.fixedField` $`H`
({forward}`TauCeti.fixedPointsSubalgebraIntegralClosureEquiv`). When $`H` is normal, this
equivalence intertwines the quotient action of $`\operatorname{Gal}(L/K) / H` with
{name}`IsGalois.normalAutEquivQuotient` applied to $`H`
({forward}`TauCeti.fixedPointsSubalgebraIntegralClosureEquiv_smul`), and transfers
{name}`IsLocalRing` from $`\operatorname{integralClosure}(A, L)` to
$`\operatorname{integralClosure}(A, \operatorname{fixedField}(H))`.

## Main definitions and results

* {forward}`TauCeti.fixedPointsSubalgebraIntegralClosureEquiv`: an $`A`-algebra isomorphism from
  $`\operatorname{integralClosure}(A, L)^H` to
  $`\operatorname{integralClosure}(A, \operatorname{fixedField}(H))`.
* {forward}`TauCeti.fixedPointsSubalgebraIntegralClosureEquiv_smul` and
  {forward}`TauCeti.fixedPointsSubalgebraIntegralClosureEquiv_symm_smul`: equivariance under the
  quotient action of $`\operatorname{Gal}(L/K) / H` and {name}`IsGalois.normalAutEquivQuotient`
  applied to $`H`.
* {forward}`TauCeti.instIsLocalRingIntegralClosureFixedField`: transfers {name}`IsLocalRing` to
  $`\operatorname{integralClosure}(A, \operatorname{fixedField}(H))`.
-/

public section

namespace TauCeti

section FixedFieldEquiv

open _root_.IntermediateField

variable (A : Type*) {K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] (H : Subgroup (L ≃ₐ[K] L))

/-- The {lean}`A`-subalgebra of {lean}`H`-fixed elements of {lean}`integralClosure A L` is
isomorphic as an {lean}`A`-algebra to {lean}`integralClosure A (IntermediateField.fixedField H)`. -/
def fixedPointsSubalgebraIntegralClosureEquiv :
    FixedPoints.subalgebra A (integralClosure A L) H ≃ₐ[A] integralClosure A (fixedField H) :=
  haveI := IsScalarTower.to₁₃₄ A K (fixedField H) L
  { toFun x := ⟨⟨(x.val : L), fun h ↦ congrArg Subtype.val (x.property h)⟩,
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (fixedField H) L)
        (fixedField H).val.injective).mp x.val.property⟩
    invFun y := ⟨⟨(y.val : L), y.property.map (IsScalarTower.toAlgHom A (fixedField H) L)⟩,
      fun h ↦ Subtype.ext (y.val.property h)⟩
    left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl
    map_smul' _ _ := rfl }

@[simp]
theorem coe_fixedPointsSubalgebraIntegralClosureEquiv_apply
    (x : FixedPoints.subalgebra A (integralClosure A L) H) :
    (((fixedPointsSubalgebraIntegralClosureEquiv A H x : integralClosure A (fixedField H)) :
      fixedField H) : L) = ((x : integralClosure A L) : L) :=
  (rfl)

@[simp]
theorem coe_fixedPointsSubalgebraIntegralClosureEquiv_symm_apply
    (y : integralClosure A (fixedField H)) :
    (((fixedPointsSubalgebraIntegralClosureEquiv A H).symm y : integralClosure A L) : L) =
      ((y : fixedField H) : L) :=
  (rfl)

section Galois

variable [FiniteDimensional K L] [IsGalois K L] [H.Normal]

/-- {name}`fixedPointsSubalgebraIntegralClosureEquiv` intertwines the quotient action of
$`\operatorname{Gal}(L/K) / H` with the Galois action of {lean}`Gal(fixedField H / K)` via
{lean}`IsGalois.normalAutEquivQuotient H`. -/
@[simp]
theorem fixedPointsSubalgebraIntegralClosureEquiv_smul (q : (L ≃ₐ[K] L) ⧸ H)
    (x : FixedPoints.subalgebra A (integralClosure A L) H) :
    fixedPointsSubalgebraIntegralClosureEquiv A H (q • x) =
      IsGalois.normalAutEquivQuotient H q • fixedPointsSubalgebraIntegralClosureEquiv A H x := by
  induction q using QuotientGroup.induction_on with | H σ =>
    exact Subtype.ext <| Subtype.ext <| by
      simp [IsGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply,
        AlgEquiv.smul_def]
      -- Quotient action on `FixedPoints.subalgebra` reduces definitionally to the representative.
      rfl

/-- {lean}`(fixedPointsSubalgebraIntegralClosureEquiv A H).symm` intertwines the Galois action of
{lean}`Gal(fixedField H / K)` with {lean}`(IsGalois.normalAutEquivQuotient H).symm`. -/
@[simp]
theorem fixedPointsSubalgebraIntegralClosureEquiv_symm_smul
    (τ : fixedField H ≃ₐ[K] fixedField H) (y : integralClosure A (fixedField H)) :
    (fixedPointsSubalgebraIntegralClosureEquiv A H).symm (τ • y) =
      (IsGalois.normalAutEquivQuotient H).symm τ •
        (fixedPointsSubalgebraIntegralClosureEquiv A H).symm y :=
  (fixedPointsSubalgebraIntegralClosureEquiv A H).injective <| by simp

end Galois

variable {A H} in
/-- If {lean}`integralClosure A L` is local, so is {lean}`integralClosure A (fixedField H)`. -/
instance instIsLocalRingIntegralClosureFixedField [IsLocalRing (integralClosure A L)] :
    IsLocalRing (integralClosure A (fixedField H)) :=
  haveI := IsScalarTower.to₁₃₄ A K (fixedField H) L
  isLocalRing_integralClosure_of_injective
    (f := IsScalarTower.toAlgHom A (fixedField H) L) (fixedField H).val.injective

end FixedFieldEquiv

end TauCeti
