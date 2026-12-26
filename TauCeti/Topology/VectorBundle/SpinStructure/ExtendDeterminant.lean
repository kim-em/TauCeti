/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a $`\operatorname{Spin}^c` structure induced by a lift

Let $`s` be a lift of the orthonormal frame bundle of $`E` along
$`\rho : G \to \operatorname{SO}(n)`, and let $`\sigma : G \to \operatorname{Spin}^c(n)` (a
continuous homomorphism) be a continuous lift of $`\rho` along the rotation homomorphism. The
$`\operatorname{Spin}^c` structure the extension of $`s` along $`\sigma` has principal bundle
$`P \times_\sigma \operatorname{Spin}^c(n)`, so its determinant line
$`(P \times_\sigma \operatorname{Spin}^c(n)) \times_{\det} \mathbb{C}` is the line bundle
$`P \times_{\det \circ \sigma} \mathbb{C}` associated to $`P` by the character $`\det \circ \sigma`
of $`G`.

The model $`\mathbb{C}` with $`G` acting through $`\det \circ \sigma` is
{forward}`TauCeti.SpinCStructure.LiftDeterminantModel` of $`\sigma`. The comparison
$`[[p, 1], w] \mapsto [p, w]` is a fibrewise continuous linear equivalence
({forward}`TauCeti.OrthonormalFrameLift.determinantLineExtendSpinCEquiv`), continuous on total
spaces, so the first Chern class of {name}`TauCeti.OrthonormalFrameLift.extendSpinC` of $`s` along
$`\sigma` is that of
$`P \times_{\det \circ \sigma} \mathbb{C}`
({forward}`TauCeti.OrthonormalFrameLift.firstChernClass_extendSpinC`).

For the unitary frames of a complex structure on a rank-four bundle and the canonical lift
$`U(2) \to \operatorname{Spin}^c(4)`, $`\det \circ \sigma` is the complex determinant
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Determinant")}`TauCeti.toComplex_smul_unitarySpinCLiftContinuousMonoidHom`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.LiftDeterminantModel` of $`\sigma`: $`\mathbb{C}` with $`G`
  acting through $`\det \circ \sigma` and $`\operatorname{Spin}^c(n)` through $`\det`.
* {forward}`TauCeti.OrthonormalFrameLift.determinantLineExtendSpinCEquiv`: the fibrewise
  identification of the determinant line of {name}`TauCeti.OrthonormalFrameLift.extendSpinC` of
  $`s` along $`\sigma` with $`P \times_{\det \circ \sigma} \mathbb{C}`.

## Main results

* {forward}`TauCeti.OrthonormalFrameLift.determinantLineExtendSpinCEquiv_mk_inl` and
  {forward}`TauCeti.OrthonormalFrameLift.determinantLineExtendSpinCEquiv_symm_mk`: the
  identification sends $`[[p, 1], w]` to $`[p, w]`.
* {forward}`TauCeti.OrthonormalFrameLift.continuous_determinantLineExtendSpinCEquiv`: it is
  continuous on total spaces.
* {forward}`TauCeti.OrthonormalFrameLift.firstChernClass_extendSpinC`: $`c_1` of
  {name}`TauCeti.OrthonormalFrameLift.extendSpinC` of $`s` along $`\sigma` is the first Chern class
  of $`P \times_{\det \circ \sigma} \mathbb{C}`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module

namespace TauCeti

namespace SpinCStructure

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The determinant model $`\mathbb{C}` on which a group {lean}`G` acts through
$`\det \circ \sigma`, for a continuous homomorphism $`\sigma : G \to \operatorname{Spin}^c(n)`, and
$`\operatorname{Spin}^c(n)` acts through its determinant character as on
{lean}`TauCeti.SpinCStructure.DeterminantModel n`. -/
@[expose] def LiftDeterminantModel (_σ : G →ₜ* spinCGroup (realCliffordForm n 0) hQn) : Type :=
  DeterminantModel n

namespace LiftDeterminantModel

variable (σ : G →ₜ* spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))

instance instNormedAddCommGroup : NormedAddCommGroup (LiftDeterminantModel σ) :=
  inferInstanceAs (NormedAddCommGroup (DeterminantModel n))

instance instInnerProductSpace : InnerProductSpace ℂ (LiftDeterminantModel σ) :=
  inferInstanceAs (InnerProductSpace ℂ (DeterminantModel n))

instance instFiniteDimensional : FiniteDimensional ℂ (LiftDeterminantModel σ) :=
  inferInstanceAs (FiniteDimensional ℂ (DeterminantModel n))

/-- $`\operatorname{Spin}^c(n)` acts on the model through its determinant character. -/
instance instDistribMulActionSpinC :
    DistribMulAction (spinCGroup (realCliffordForm n 0) hQn) (LiftDeterminantModel σ) :=
  inferInstanceAs
    (DistribMulAction (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n))

instance instContinuousSMulSpinC :
    ContinuousSMul (spinCGroup (realCliffordForm n 0) hQn) (LiftDeterminantModel σ) :=
  inferInstanceAs
    (ContinuousSMul (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n))

instance instSMulCommClassSpinC :
    SMulCommClass (spinCGroup (realCliffordForm n 0) hQn) ℂ (LiftDeterminantModel σ) :=
  inferInstanceAs
    (SMulCommClass (spinCGroup (realCliffordForm n 0) hQn) ℂ (DeterminantModel n))

/-- {lean}`G` acts on the model through {lean}`σ`. -/
instance instDistribMulAction : DistribMulAction G (LiftDeterminantModel σ) :=
  DistribMulAction.compHom _ σ.toMonoidHom

instance instSMulCommClass : SMulCommClass G ℂ (LiftDeterminantModel σ) where
  -- `g` acts as `σ g` (`smul_def`), and the scalars commute with `Spinᶜ(n)` on the underlying
  -- `DeterminantModel n`, of which `LiftDeterminantModel σ` is a synonym.
  smul_comm g c w := smul_comm (σ g) c (show DeterminantModel n from w)

instance instContinuousSMul : ContinuousSMul G (LiftDeterminantModel σ) :=
  ⟨(continuous_smul (M := spinCGroup (realCliffordForm n 0) hQn)
    (X := LiftDeterminantModel σ)).comp ((σ.continuous.comp continuous_fst).prodMk
      continuous_snd)⟩

/-- {lean}`g` acts on the model as {lean}`σ g`. -/
theorem smul_def (g : G) (w : LiftDeterminantModel σ) : g • w = σ g • w :=
  (rfl)

variable {σ}

/-- The model as $`\mathbb{C}`. -/
def toComplex : LiftDeterminantModel σ ≃ₗᵢ[ℂ] ℂ := DeterminantModel.toComplex

/-- {lean}`g` acts on the model by multiplication by $`\det(\sigma(g))`. -/
@[simp]
theorem toComplex_smul (g : G) (w : LiftDeterminantModel σ) :
    toComplex (g • w) = (spinCGroup.det _ hQn (σ g) : ℂ) * toComplex w :=
  DeterminantModel.toComplex_smul (σ g) w

variable (σ) in
/-- The identity of $`\mathbb{C}`, from the determinant model of $`\operatorname{Spin}^c(n)` to the
model of {lean}`σ`. -/
def ofDeterminantModel : DeterminantModel n ≃L[ℂ] LiftDeterminantModel σ :=
  ContinuousLinearEquiv.refl ℂ (DeterminantModel n)

@[simp]
theorem toComplex_ofDeterminantModel (w : DeterminantModel n) :
    toComplex (ofDeterminantModel σ w) = DeterminantModel.toComplex w :=
  (rfl)

@[simp]
theorem toComplex_ofDeterminantModel_symm (w : LiftDeterminantModel σ) :
    DeterminantModel.toComplex ((ofDeterminantModel σ).symm w) = toComplex w :=
  (rfl)

variable (σ) in
/-- The model has complex dimension one. -/
theorem finrank_eq_one : finrank ℂ (LiftDeterminantModel σ) = 1 :=
  DeterminantModel.finrank_eq_one n

end LiftDeterminantModel

end SpinCStructure

namespace OrthonormalFrameLift

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
/-- The group `Spinᶜ(n)`. -/
local notation "SpinCn" => spinCGroup (realCliffordForm n 0) hQn

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type} [Group G] [TopologicalSpace G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (s : OrthonormalFrameLift F V n G ρ)
  (σ : G →ₜ* spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
  (hσρ : ((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
    (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _)).comp σ.toMonoidHom = ρ)

/-- *The determinant line of the $`\operatorname{Spin}^c` structure induced by a lift*, at a fibre:
the determinant line $`(P \times_\sigma \operatorname{Spin}^c(n)) \times_{\det} \mathbb{C}` of
{lean}`s.extendSpinC σ` is identified with the line $`P \times_{\det \circ \sigma} \mathbb{C}`
associated to {name}`P` by the character $`\det \circ \sigma` of {lean}`G`, by
$`[[p, 1], w] \mapsto [p, w]`
({forward}`TauCeti.OrthonormalFrameLift.determinantLineExtendSpinCEquiv_mk_inl`). It is
{name}`TauCeti.PrincipalBundle.Extend.associatedContinuousLinearEquiv`; the determinant line of
{lean}`s.extendSpinC σ` is by definition the associated bundle of
$`P \times_\sigma \operatorname{Spin}^c(n)` with model
{lean}`TauCeti.SpinCStructure.DeterminantModel n`, of which
{lean}`SpinCStructure.LiftDeterminantModel σ` is a synonym.
-/
def determinantLineExtendSpinCEquiv (x : X) :
    (s.extendSpinC (σ : G →* SpinCn) σ.continuous hσρ).determinantLine x ≃L[ℂ]
      AssociatedBundle G s.P (SpinCStructure.LiftDeterminantModel σ) x :=
  PrincipalBundle.Extend.associatedContinuousLinearEquiv ℂ (P := s.P) (σ : G →* SpinCn) σ.continuous
    (SpinCStructure.LiftDeterminantModel.smul_def σ) x

/-- The identification of determinant lines sends $`[[p, 1], w]` to $`[p, w]`. -/
@[simp]
theorem determinantLineExtendSpinCEquiv_mk_inl {x : X} (p : s.P x)
    (w : SpinCStructure.DeterminantModel n) :
    s.determinantLineExtendSpinCEquiv σ hσρ x
        (AssociatedBundle.mk SpinCn
          (PrincipalBundle.Extend.inl (σ : G →* SpinCn) σ.continuous p) w) =
      AssociatedBundle.mk G p (SpinCStructure.LiftDeterminantModel.ofDeterminantModel σ w) :=
  -- `ofDeterminantModel σ` is the identity of the synonym `LiftDeterminantModel σ`.
  PrincipalBundle.Extend.associatedContinuousLinearEquiv_inl (σ : G →* SpinCn) σ.continuous
    (SpinCStructure.LiftDeterminantModel.smul_def σ) p _

/-- The inverse identification of determinant lines sends $`[p, w]` to $`[[p, 1], w]`. -/
@[simp]
theorem determinantLineExtendSpinCEquiv_symm_mk {x : X} (p : s.P x)
    (w : SpinCStructure.LiftDeterminantModel σ) :
    (s.determinantLineExtendSpinCEquiv σ hσρ x).symm (AssociatedBundle.mk G p w) =
      AssociatedBundle.mk SpinCn (PrincipalBundle.Extend.inl (σ : G →* SpinCn) σ.continuous p)
        ((SpinCStructure.LiftDeterminantModel.ofDeterminantModel σ).symm w) :=
  PrincipalBundle.Extend.associatedContinuousLinearEquiv_symm_mk (σ : G →* SpinCn) σ.continuous
    (SpinCStructure.LiftDeterminantModel.smul_def σ) p w

/-- *The identification of determinant lines is continuous* on total spaces: it is the
homeomorphism {name}`PrincipalBundle.Extend.associatedHomeomorph` of associated bundles of the
extension. -/
theorem continuous_determinantLineExtendSpinCEquiv :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel n)
        (s.extendSpinC (σ : G →* SpinCn) σ.continuous hσρ).determinantLine ↦
      TotalSpace.mk' (SpinCStructure.LiftDeterminantModel σ) v.proj
        (s.determinantLineExtendSpinCEquiv σ hσρ v.proj v.snd) :=
  PrincipalBundle.Extend.continuous_associatedContinuousLinearEquiv (P := s.P) (σ : G →* SpinCn)
    σ.continuous (SpinCStructure.LiftDeterminantModel.smul_def σ)

/-- *The first Chern class of the $`\operatorname{Spin}^c` structure induced by a lift* {lean}`s`
along {lean}`σ` is the first Chern class of the line bundle
$`P \times_{\det \circ \sigma} \mathbb{C}` associated to the lift by the character
$`\det \circ \sigma`. -/
theorem firstChernClass_extendSpinC :
    (s.extendSpinC (σ : G →* SpinCn) σ.continuous hσρ).firstChernClass =
      lineFirstChernClass (SpinCStructure.LiftDeterminantModel σ)
        (AssociatedBundle G s.P (SpinCStructure.LiftDeterminantModel σ))
        (SpinCStructure.LiftDeterminantModel.finrank_eq_one σ) := by
  rw [SpinCStructure.firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (SpinCStructure.LiftDeterminantModel.finrank_eq_one σ)
    (SpinCStructure.DeterminantModel.finrank_eq_one n)
    (φ := s.determinantLineExtendSpinCEquiv σ hσρ)
    (s.continuous_determinantLineExtendSpinCEquiv σ hσρ)

end OrthonormalFrameLift

end TauCeti
