/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Completion
public import TauCeti.RingTheory.AdicCompletion.Basis
public import TauCeti.RingTheory.AdicCompletion.Filtered
public import TauCeti.RingTheory.AdicCompletion.Orthonormalizable

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# PBW series in the integral completed enveloping algebra

Let $`R` be a ring that is complete and separated for an ideal $`I`, for instance a complete
discrete valuation ring with $`I = (\pi)`, and let $`L` be an $`R`-Lie algebra with a basis $`b`
indexed by a linearly ordered type $`\iota`. The ordered PBW monomials $`u^{\alpha}`, $`\alpha` a
finitely supported function from $`\iota` to $`\mathbb{N}`, form an $`R`-basis of the enveloping
algebra $`U(L)` ({name}`Module.Basis.pbwBasis`). This file shows that the integral completed
enveloping algebra $`\hat{U}(L)`, that is {name}`Ideal.envelopingAdicCompletion` applied to $`I` and
$`L`, consists exactly of the convergent PBW series $`\sum_{\alpha} c(\alpha) \cdot u^{\alpha}` with
coefficients $`c \alpha \in R` tending to zero $`I`-adically.

* {forward_lean}`Module.Basis.envelopingAdicCoeff b I α` is the $`\alpha`-th PBW coefficient on
  $`\hat{U}(L)`; on $`U(L)` it is the PBW coordinate.
* An element of $`\hat{U}(L)` vanishes in $`U(L) / I^{k+1} U(L)` exactly when all of its
  coefficients lie in $`I^{k+1}`. With $`I = (\pi)` this says that the norm on $`\hat{U}(L)` with
  unit ball $`\hat{U}(L)` is the supremum of the absolute values of the PBW coefficients.
* {forward}`Module.Basis.envelopingAdicCoeffEquiv` applied to $`b` and $`I` identifies $`\hat{U}(L)`
  with the families tending to zero, and every element is the limit of the partial sums of its PBW
  series
  ({forward}`Module.Basis.extendedIdealCompletionProjection_sub_sum_envelopingAdicCoeff_smul_eq_zero`).

Without completeness of $`R`, $`\hat{U}(L)` is still the completion of the free module on the PBW
monomials, and so is orthonormalizable when $`I` is finitely generated
({forward}`Ideal.isOrthonormalizable_envelopingAdicCompletion`).

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.4 Example (c), §3.7 and §10.4.
* W. Fu, _Sharp bounds for multiplicities of Bianchi modular forms_, Annals of Mathematics
  200 (2024), §4.
-/

public section

noncomputable section

namespace Module.Basis

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] {ι : Type*}
  [LinearOrder ι] (b : Basis ι R L) (I : Ideal R) [IsAdicComplete I R]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- The {lean}`α`-th PBW coefficient of an element of the integral completed enveloping algebra: the
completion of the coordinate of the ordered PBW monomial $`u^{\alpha}` in $`U(L)`. -/
def envelopingAdicCoeff (α : ι →₀ ℕ) : I.envelopingAdicCompletion L →ₗ[R] R :=
  b.pbwBasis.adicCompletionCoord I α ∘ₗ (I.extendedIdealCompletionEquiv (A := U)).symm.toLinearMap

/-- The PBW coefficients of {lean}`x` are the coordinates, in the PBW basis, of {lean}`x` regarded
as an element of the module-adic completion of $`U(L)`. -/
theorem envelopingAdicCoeff_apply (α : ι →₀ ℕ) (x : I.envelopingAdicCompletion L) :
    b.envelopingAdicCoeff I α x =
      b.pbwBasis.adicCompletionCoord I α ((I.extendedIdealCompletionEquiv (A := U)).symm x) :=
  (rfl)

/-- On the image of $`U(L)`, the coefficients are the PBW coordinates. -/
@[simp]
theorem envelopingAdicCoeff_toCompletion (α : ι →₀ ℕ) (u : U) :
    b.envelopingAdicCoeff I α ((I.map (algebraMap R U)).algFiltration.toCompletion u) =
      b.pbwBasis.repr u α := by
  simp [envelopingAdicCoeff_apply]

/-- Modulo $`I^{k+1}`, the coefficients of {lean}`x` are the finite-order PBW coordinates of its
image in $`U(L) / I^{k+1} U(L)`. -/
theorem mk_envelopingAdicCoeff (k : ℕ) (x : I.envelopingAdicCompletion L) (α : ι →₀ ℕ) :
    Ideal.Quotient.mk (I ^ (k + 1)) (b.envelopingAdicCoeff I α x) =
      b.adicQuotientPBWEquiv I (k + 1) (Ideal.extendedIdealCompletionProjection I k x) α := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval I U (k + 1) ((I.extendedIdealCompletionEquiv (A := U)).symm x))
  have hx : Ideal.extendedIdealCompletionProjection I k x = Ideal.Quotient.mk _ u := by
    rw [← Ideal.extendedIdealQuotientEquiv_mk, hu, Ideal.eval_extendedIdealCompletionEquiv_symm,
      LinearEquiv.apply_symm_apply]
  rw [hx, adicQuotientPBWEquiv_mk, Ideal.Quotient.eq, envelopingAdicCoeff_apply]
  exact b.pbwBasis.adicCompletionCoord_sub_repr_mem I hu.symm α

/-- *The order of vanishing is read off from the PBW coefficients.* An element of $`\hat{U}(L)`
vanishes in $`U(L) / I^{k+1} U(L)` exactly when all of its PBW coefficients lie in $`I^{k+1}`. -/
theorem extendedIdealCompletionProjection_eq_zero_iff {k : ℕ} {x : I.envelopingAdicCompletion L} :
    Ideal.extendedIdealCompletionProjection I k x = 0 ↔
      ∀ α, b.envelopingAdicCoeff I α x ∈ I ^ (k + 1) := by
  rw [← (Ideal.extendedIdealQuotientEquiv (A := U) I (k + 1)).symm.map_eq_zero_iff,
    ← Ideal.eval_extendedIdealCompletionEquiv_symm,
    b.pbwBasis.eval_eq_zero_iff_forall_adicCompletionCoord_mem]
  simp only [envelopingAdicCoeff_apply]

/-- Elements of $`\hat{U}(L)` with the same PBW coefficients are equal. -/
theorem envelopingAdicCompletion_ext_elem {x y : I.envelopingAdicCompletion L}
    (h : ∀ α, b.envelopingAdicCoeff I α x = b.envelopingAdicCoeff I α y) : x = y :=
  (I.extendedIdealCompletionEquiv (A := U)).symm.injective
    (b.pbwBasis.adicCompletion_ext_elem I (by simpa only [envelopingAdicCoeff_apply] using h))

/-- The PBW coefficients of an element of $`\hat{U}(L)` tend to zero {lean}`I`-adically. -/
theorem envelopingAdicCoeff_mem_restrictedFamilies (x : I.envelopingAdicCompletion L) :
    (fun α => b.envelopingAdicCoeff I α x) ∈ I.restrictedFamilies (ι →₀ ℕ) := by
  simpa only [envelopingAdicCoeff_apply] using
    b.pbwBasis.adicCompletionCoord_mem_restrictedFamilies I _

/-- *Every family tending to zero is the family of PBW coefficients* of an element of $`\hat{U}(L)`,
the sum of the PBW series with these coefficients. -/
theorem exists_envelopingAdicCoeff_eq {c : (ι →₀ ℕ) → R}
    (hc : c ∈ I.restrictedFamilies (ι →₀ ℕ)) :
    ∃ x : I.envelopingAdicCompletion L, ∀ α, b.envelopingAdicCoeff I α x = c α := by
  obtain ⟨y, hy⟩ := b.pbwBasis.exists_adicCompletionCoord_eq I hc
  exact ⟨I.extendedIdealCompletionEquiv y, fun α => by
    simpa [envelopingAdicCoeff_apply] using hy α⟩

/-- *$`\hat{U}(L)` is the module of convergent PBW series*: the PBW coefficients identify it with
the families of coefficients tending to zero {lean}`I`-adically. -/
def envelopingAdicCoeffEquiv :
    I.envelopingAdicCompletion L ≃ₗ[R] I.restrictedFamilies (ι →₀ ℕ) :=
  (I.extendedIdealCompletionEquiv (A := U)).symm ≪≫ₗ b.pbwBasis.adicCompletionCoordEquiv I

/-- The equivalence {name}`Module.Basis.envelopingAdicCoeffEquiv` sends an element of $`\hat{U}(L)`
to its family of PBW coefficients. -/
@[simp]
theorem envelopingAdicCoeffEquiv_apply_coe (x : I.envelopingAdicCompletion L) (α : ι →₀ ℕ) :
    (b.envelopingAdicCoeffEquiv I x : (ι →₀ ℕ) → R) α = b.envelopingAdicCoeff I α x := by
  simp [envelopingAdicCoeffEquiv, envelopingAdicCoeff_apply]

/-- The sum of a PBW series with coefficients tending to zero has these coefficients. -/
@[simp]
theorem envelopingAdicCoeff_envelopingAdicCoeffEquiv_symm
    (c : I.restrictedFamilies (ι →₀ ℕ)) (α : ι →₀ ℕ) :
    b.envelopingAdicCoeff I α ((b.envelopingAdicCoeffEquiv I).symm c) = (c : (ι →₀ ℕ) → R) α := by
  rw [← envelopingAdicCoeffEquiv_apply_coe, LinearEquiv.apply_symm_apply]

/-- *Elements of $`\hat{U}(L)` are convergent PBW series.* If a finite set {lean}`t` of exponents
contains every $`\alpha` whose coefficient does not lie in $`I^{k+1}`, then {lean}`x` agrees modulo
$`I^{k+1} U(L)` with the partial sum $`\sum_{\alpha \in t} c(\alpha) \cdot u^{\alpha}` of its PBW
series. -/
theorem extendedIdealCompletionProjection_sub_sum_envelopingAdicCoeff_smul_eq_zero
    (x : I.envelopingAdicCompletion L) {k : ℕ} (t : Finset (ι →₀ ℕ))
    (ht : ∀ α ∉ t, b.envelopingAdicCoeff I α x ∈ I ^ (k + 1)) :
    Ideal.extendedIdealCompletionProjection I k
      (x - (I.map (algebraMap R U)).algFiltration.toCompletion
        (∑ α ∈ t, b.envelopingAdicCoeff I α x • b.pbwBasis α)) = 0 := by
  rw [← (Ideal.extendedIdealQuotientEquiv (A := U) I (k + 1)).symm.map_eq_zero_iff,
    ← Ideal.eval_extendedIdealCompletionEquiv_symm, map_sub,
    Ideal.extendedIdealCompletionEquiv_symm_toCompletion]
  simpa only [envelopingAdicCoeff_apply] using
    b.pbwBasis.eval_sub_sum_adicCompletionCoord_smul_eq_zero I _ t
      (by simpa only [envelopingAdicCoeff_apply] using ht)

end Module.Basis

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (L : Type*) [LieRing L] [LieAlgebra R L]

/-- Over a finitely generated ideal, the integral completed enveloping algebra of a Lie algebra
that is free as an {lean}`R`-module is orthonormalizable: it is the completion of the free module on
the PBW monomials. No completeness of {lean}`R` is needed. -/
theorem isOrthonormalizable_envelopingAdicCompletion (hI : I.FG) [Module.Free R L] :
    TauCeti.IsOrthonormalizable I (I.envelopingAdicCompletion L) := by
  let : LinearOrder (Module.Free.ChooseBasisIndex R L) :=
    IsWellOrder.linearOrder WellOrderingRel
  let : Module.Free R (UniversalEnvelopingAlgebra R L) :=
    Module.Free.of_basis (Module.Free.chooseBasis R L).pbwBasis
  have := TauCeti.IsOrthonormalizable.adicCompletion (M := UniversalEnvelopingAlgebra R L) hI
  exact .of_linearEquiv I.extendedIdealCompletionEquiv

end Ideal
