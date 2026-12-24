/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Cohomological
public import TauCeti.Geometry.Hodge.WeightOne.Standard
import scripts.DocRoles

set_option doc.verso true

/-!
# Homological and cohomological structures on the Gaussian lattice

On the Gaussian lattice $`\Lambda = \mathbb{Z} + i\mathbb{Z}`, written $`\mathbb{Z}^{1 \oplus 1}`
with the standard complex structure $`J` and the standard principal Riemann form
{forward (full := TauCeti.CohomologicalHodgeExamples.E₀)}`E₀`
({name}`TauCeti.Hodge.StandardWeightOne.riemannForm` in the namespace
TauCeti.Hodge.StandardWeightOne):

* the homological structure on $`\Lambda = H_1` has Weil operator $`C = -J`, and its polarizing form
  is $`Q = -E_0`: at $`v = 1`, $`Q(Cv, v) = E_0(Jv, v) = 1 > 0`, while $`E_0(Cv, v) = -1 < 0`, so
  {forward (full := TauCeti.CohomologicalHodgeExamples.E₀)}`E₀` itself does not polarize it;
* the cohomological structure on $`H^1 = \operatorname{Hom}(\Lambda, \mathbb{Z})` has Weil operator
  the transpose of $`J`, and is polarized by the dual form $`(-E_0)^\vee`;
* for the doubled form $`E = 2E_0`, which is not principal, the integral form $`2 (-E)^\vee`
  polarizes the cohomological structure.
-/

public section

namespace TauCeti.CohomologicalHodgeExamples

open LinearMap Matrix TauCeti.Hodge TauCeti.Hodge.StandardWeightOne
open TauCeti.AlmostComplexStructure

/-- The lattice $`\mathbb{Z} + i\mathbb{Z}`, as $`\mathbb{Z}^{1 \oplus 1}`. -/
abbrev Λ : Type := StandardWeightOne.Lattice Unit

/-- The standard complex structure on $`\mathbb{R} \otimes \Lambda = \mathbb{C}`. -/
noncomputable abbrev J₀ : AlmostComplexStructure (Realification Λ) :=
  StandardWeightOne.almostComplexStructure Unit

/-- The standard principal Riemann form {name}`E₀` on $`\mathbb{Z} + i\mathbb{Z}`. -/
noncomputable abbrev E₀ : LinearMap.BilinForm ℤ Λ := riemannForm Unit

/-- The base change $`\mathbb{Z}^{1 \oplus 1} \to \mathbb{C}^{1 \oplus 1}`. -/
abbrev hℂ : IsBaseChange ℂ (latticeToComplex Unit) := isBaseChange_latticeToComplex Unit

/-- The vector $`1 \in \mathbb{Z} + i\mathbb{Z}`. -/
abbrev one : Λ := Pi.single (Sum.inl ()) 1

/-- {name}`E₀` is principal. -/
instance instIsPerfPairE₀ : E₀.IsPerfPair := isPerfPair_riemannForm Unit

/-- {name}`E₀` is a Riemann form for {name}`J₀`. -/
theorem isRiemannForm_E₀ : J₀.IsRiemannForm E₀ := isRiemannForm_riemannForm Unit

/-- The complexification of {name}`J₀` is the matrix {name}`J`. -/
theorem latticeComplexification_J₀ : J₀.latticeComplexification hℂ = toLin' (J Unit ℂ) :=
  latticeComplexification_almostComplexStructure Unit

/-- *The homological Weil operator is $`C = -J`.* -/
theorem homological_weilOperator_J₀ :
    (RiemannForm.homological J₀ hℂ).weilOperator = -toLin' (J Unit ℂ) := by
  rw [RiemannForm.homological_weilOperator, latticeComplexification_J₀]

/-- On the lattice, {name}`J` sends $`1` to $`i`. -/
theorem J_mulVec_one : J Unit ℤ *ᵥ one = Pi.single (Sum.inr ()) 1 := by
  ext (_ | _) <;> simp [J]

/-- *$`Q = -E_0` is positive against $`C = -J`:* $`Q(Cv, v) = E_0(Jv, v) = 1` at $`v = 1`. -/
theorem neg_E₀_neg_J_one : (-E₀) (-(J Unit ℤ *ᵥ one)) one = 1 := by
  rw [J_mulVec_one]
  simp

/-- *{name}`E₀` is negative against $`C = -J`:* $`E_0(Cv, v) = -1` at $`v = 1`. -/
theorem E₀_neg_J_one : E₀ (-(J Unit ℤ *ᵥ one)) one = -1 := by
  rw [J_mulVec_one]
  simp

/-- $`-E_0` polarizes the homological structure. -/
theorem isPolarization_homological_J₀ :
    IsPolarization hℂ (RiemannForm.homological J₀ hℂ) (-E₀) :=
  isRiemannForm_E₀.isPolarization_homological hℂ

/-- *The cohomological Weil operator is the transpose of {name}`J`.* -/
theorem cohomological_weilOperator_J₀ :
    (RiemannForm.cohomological J₀ hℂ).weilOperator = (toLin' (J Unit ℂ)).dualMap := by
  rw [RiemannForm.cohomological_weilOperator, latticeComplexification_J₀]

/-- *The dual form of $`-E_0` polarizes the cohomological structure.* -/
theorem isPolarization_cohomological_J₀ :
    IsPolarization (isBaseChange_dualLatticeMap hℂ) (RiemannForm.cohomological J₀ hℂ)
      ((-E₀).scaledDualForm isRiemannForm_E₀.injective_neg 1
        E₀.one_smul_mem_range_neg_of_isPerfPair) :=
  isRiemannForm_E₀.isPolarization_cohomological_one hℂ

/-- The doubled form $`E = 2 E_0`. -/
noncomputable abbrev E : LinearMap.BilinForm ℤ Λ := (2 : ℕ) • E₀

/-- $`2 E_0` is a Riemann form for {name}`J₀`. -/
theorem isRiemannForm_E : J₀.IsRiemannForm E := isRiemannForm_E₀.scale two_pos

/-- The cokernel of $`E^\flat` is killed by $`2`. -/
theorem two_smul_mem_range_E (η : Module.Dual ℤ Λ) : (2 : ℤ) • η ∈ LinearMap.range E :=
  ⟨E₀.toPerfPair.symm η, by simp [ofNat_zsmul]⟩

/-- *For $`E = 2 E_0`, the integral form $`2 (-E)^\vee` polarizes the cohomological structure.* -/
theorem isPolarization_cohomological_E :
    IsPolarization (isBaseChange_dualLatticeMap hℂ) (RiemannForm.cohomological J₀ hℂ)
      ((-E).scaledDualForm isRiemannForm_E.injective_neg 2
        (E.smul_mem_range_neg 2 two_smul_mem_range_E)) :=
  isRiemannForm_E.isPolarization_cohomological hℂ two_smul_mem_range_E two_pos

end TauCeti.CohomologicalHodgeExamples
