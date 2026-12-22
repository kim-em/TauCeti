/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant forms classify the continuous second cohomology of formal currents

The residue class $`[c_{\Phi}]` of an invariant symmetric form $`\Phi` on a Lie algebra $`L` is the
class of the residue cocycle
$`(f \otimes x, g \otimes y) \mapsto \operatorname{Res}(f dg) \Phi(x, y)` in the continuous second
cohomology of the formal currents $`R(\!(X)\!) \otimes_{R} L` with trivial coefficients. Since
$`[c_{\Phi}]` depends linearly on $`\Phi`, this file packages it as a linear map
{forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClass` on the submodule
{name}`TauCeti.LieModule.invariantForms` applied to $`R`, $`L` and $`L` of invariant symmetric
forms.

Over every commutative ring this map is injective for every Lie algebra $`L`: a continuous
cohomology class determines the form whose residue cocycle represents it. When $`L` is
finite-dimensional with nondegenerate Killing form over a field of characteristic zero, that is,
when $`L` is semisimple, the map is also surjective. So for every semisimple Lie algebra, including
a finite product of simple ones
({name (scope := "TauCeti.Algebra.Lie.Killing.Prod")}`LieAlgebra.IsKilling.instProd`),
$`\Phi \mapsto [c_{\Phi}]` is a linear equivalence from the invariant symmetric forms on $`L` onto
the continuous second cohomology of its formal loop algebra
({forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClassEquiv`). No algebraic closedness and no
simplicity is needed.

The residue cocycle uses Mathlib's sign convention $`\operatorname{Res}(f dg) \Phi(x, y)`. The
affine cocycle $`c_{\kappa} = -\kappa(x, y) \operatorname{Res}(f dg)` of a level form $`\kappa` is
the residue cocycle of $`\Phi = -\kappa`, so the map $`\kappa \mapsto [c_{\kappa}]` of the affine
convention is the residue class map precomposed with negation of forms.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClass`: the linear map
  $`\Phi \mapsto [c_{\Phi}]`.
* {forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClassEquiv`: for a semisimple Lie algebra,
  the linear equivalence from invariant symmetric forms onto continuous second cohomology.

## Main results

* {forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClass_injective`: distinct invariant
  symmetric forms have distinct residue classes.
* {forward}`TauCeti.CurrentAlgebra.invariantFormsResidueClass_surjective`: every continuous class is
  the residue class of an invariant symmetric form.
* {forward}`TauCeti.CurrentAlgebra.exists_eq_smul_residueClass`: the residue class of a spanning
  form spans continuous second cohomology.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §1.3, for the classification of central
  extensions of the formal loop algebra by its continuous second cohomology.
* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., Chapter 7, for the affine central
  extension attached to an invariant form.
-/

public section

noncomputable section

namespace TauCeti.CurrentAlgebra

open TauCeti.LieModule.Cohomology TauCeti.LieModule

section CommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- *The residue class map.* The linear map $`\Phi \mapsto [c_{\Phi}]` from the invariant symmetric
forms on {lean}`L` to the continuous second cohomology of formal currents with trivial coefficients,
where $`c_{\Phi}` is the residue cocycle
$`(f \otimes x, g \otimes y) \mapsto \operatorname{Res}(f dg) \Phi(x, y)`. -/
def invariantFormsResidueClass :
    invariantForms R L L →ₗ[R] continuousSecondCohomology R (currentAlgebra R L)
      (TrivialLieModule R (currentAlgebra R L) R) where
  toFun Φ := residueClass R L Φ (mem_invariantForms_iff.mp Φ.property).1
      (mem_invariantForms_iff.mp Φ.property).2
  map_add' _ _ := residueClass_add _ _ _ _ _ _
  map_smul' r _ := residueClass_smul r _ _ _ _

@[simp]
theorem invariantFormsResidueClass_apply (Φ : invariantForms R L L) :
    invariantFormsResidueClass R L Φ =
      residueClass R L Φ (mem_invariantForms_iff.mp Φ.property).1
          (mem_invariantForms_iff.mp Φ.property).2 :=
  (rfl)

/-- The residue class map on invariant symmetric forms is injective, over every commutative
ring. -/
theorem invariantFormsResidueClass_injective :
    Function.Injective (invariantFormsResidueClass R L) := fun _ _ h ↦
  Subtype.ext ((residueClass_inj _ _ _ _).mp h)

end CommRing

section Field

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [_root_.LieAlgebra.IsKilling K L]

/-- *Every continuous class is a residue class.* Let {lean}`L` be a finite-dimensional Lie algebra
with nondegenerate Killing form over a field of characteristic zero, for instance a semisimple Lie
algebra. Then every class in the continuous second cohomology of formal currents with trivial
coefficients is the residue class of an invariant symmetric form. -/
theorem invariantFormsResidueClass_surjective :
    Function.Surjective (invariantFormsResidueClass K L) := fun a ↦ by
  obtain ⟨c, rfl⟩ := continuousSecondCohomologyMk_surjective a
  obtain ⟨Ψ, hΨ, hΨs, f, hf, hc⟩ := exists_eq_twoCochainOfBilinear_add_d₁₂ c.property
  refine ⟨⟨Ψ, mem_invariantForms_iff.mpr ⟨hΨ, hΨs⟩⟩, ?_⟩
  rw [invariantFormsResidueClass_apply, residueClass_eq_mk, continuousSecondCohomologyMk_eq_iff]
  exact ⟨-f, neg_mem hf, by
    simp only [map_neg, AddSubgroupClass.coe_sub, hc]
    abel⟩

/-- *The continuous second cohomology of formal currents is spanned by the residue class.* Under the
hypotheses of {name}`invariantFormsResidueClass_surjective`, let {lean}`Ψ` be an invariant symmetric
form on {lean}`L` spanning the invariant forms. Then every class in the continuous second cohomology
of formal currents with trivial coefficients is a multiple of the residue class of {lean}`Ψ`. -/
theorem exists_eq_smul_residueClass {Ψ : LinearMap.BilinForm K L} (hΨ : Ψ.lieInvariant L)
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ)
    (a : continuousSecondCohomology K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K)) :
    ∃ t : K, a = t • residueClass K L Ψ hΨ hΨs := by
  obtain ⟨⟨Φ, hΦ⟩, rfl⟩ := invariantFormsResidueClass_surjective a
  obtain ⟨hΦi, hΦs⟩ := mem_invariantForms_iff.mp hΦ
  obtain ⟨t, rfl⟩ := hspan Φ hΦi
  exact ⟨t, residueClass_smul t hΨ hΨs _ _⟩

variable (K L)

/-- *Invariant forms classify the continuous second cohomology of formal loops.* For a
finite-dimensional Lie algebra with nondegenerate Killing form over a field of characteristic zero,
for instance a semisimple Lie algebra, $`\Phi \mapsto [c_{\Phi}]` is a linear equivalence from the
invariant symmetric forms on {lean}`L` onto the continuous second cohomology of formal currents with
trivial coefficients. -/
def invariantFormsResidueClassEquiv :
    invariantForms K L L ≃ₗ[K] continuousSecondCohomology K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K) :=
  LinearEquiv.ofBijective (invariantFormsResidueClass K L)
    ⟨invariantFormsResidueClass_injective, invariantFormsResidueClass_surjective⟩

variable {K L}

@[simp]
theorem invariantFormsResidueClassEquiv_apply (Φ : invariantForms K L L) :
    invariantFormsResidueClassEquiv K L Φ =
      residueClass K L Φ (mem_invariantForms_iff.mp Φ.property).1
          (mem_invariantForms_iff.mp Φ.property).2 :=
  (rfl)

/-- The inverse of {name}`invariantFormsResidueClassEquiv` recovers the form from its residue class.
-/
@[simp]
theorem invariantFormsResidueClassEquiv_symm_residueClass {Φ : LinearMap.BilinForm K L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    (invariantFormsResidueClassEquiv K L).symm (residueClass K L Φ hΦ hΦs) =
      ⟨Φ, mem_invariantForms_iff.mpr ⟨hΦ, hΦs⟩⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr (rfl)

end Field

end TauCeti.CurrentAlgebra
