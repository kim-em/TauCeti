/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Rational
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Doubling
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of theta functionals under rational points

Let $`V` be a hermitian space with an adelic frame over a CM field $`E` containing primitive fourth
and seventh roots of unity. Every bounded form $`\theta` on the space of data $`\mathcal{S}(V)`
invariant under the rational vectors of $`V`, in particular every theta functional, is invariant
under the rational points: $`\theta(\omega(\gamma) f) = \theta(f)` for $`\gamma \in \Gamma_V`. Hence
the function $`y \mapsto \theta(\varrho(y) f)` attached to $`f` transforms by substitution:
$`\theta(\varrho(y) \omega(\gamma) f) = \theta(\varrho(\gamma^{-1} y) f)`.

The proof doubles $`V`. The space $`V \oplus V^-` is split along the diagonal, so its theta
functional $`\Theta` is invariant under its rational points
({name (full := TauCeti.IsotropicSplitting.apply_dataWeilRep_rationalEmbedding)}`IsotropicSplitting.apply_dataWeilRep_rationalEmbedding`),
among them $`\operatorname{diag}(\gamma, 1)`. Products factor as
$`\Theta(f \boxtimes y) = c \theta_V(f) \theta_{V^-}(y)` with $`|c| = 1`, so the theta functional
$`\theta_V` of $`V` is invariant, and so is every multiple $`\theta` of it.

## Main results

* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_rationalEmbedding`:
  $`\theta(\omega(\gamma) f) = \theta(f)` for rational $`\gamma`.
* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints`:
  the same for $`\gamma \in \Gamma_V`.
* {forward (full := TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints)}`IsLatticeInvariant.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints`:
  $`\theta(\varrho(y) \omega(\gamma) f) = \theta(\varrho(\gamma^{-1} y) f)` for
  $`\gamma \in \Gamma_V`.

## References

Ported from the source's lemma that $`\Theta` of a box product is a product
(exists_theta_boxProd_eq_mul in the namespace New.Space), the source's lemma that $`\Theta` of some
box product is nonzero (exists_theta_boxProd_ne_zero in the namespace New.Space), the source's lemma
on $`\Theta` applied to $`\omega` of rational embeddings (theta_omega_ratEmbed in the namespace
New.Space) and the source's lemma evaluating $`\omega` on rational embeddings in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). Here the invariance is stated for every bounded form invariant
under the rational vectors, and the factorisation of $`\Theta` on products is
{name (full := TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum)}`IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`.

[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.ReproducingModel.IsLatticeInvariant

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {V : FramedHermitianSpace E s} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsLatticeInvariant V.rationalVectors θ)

include hθ in
/-- *Invariance under rational points*: a bounded form {lean}`θ` on $`\mathcal{S}(V)` invariant
under the rational vectors of {lean}`V`, for instance a theta functional, satisfies
$`\theta(\omega(\gamma) f) = \theta(f)` for every rational point $`\gamma \in U(J)(E^+)`. Here
{lean}`E` contains primitive fourth and seventh roots of unity. -/
theorem apply_dataWeilRep_rationalEmbedding (γ : unitaryGroupOf V.gram) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θ f := by
  -- The negative `V⁻` of `V`, and theta functionals of `V`, `V⁻` and `V ⊕ V⁻` for
  -- right-invariant probability measures on the quotients.
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  set V' := V.neg (IsCMField.coe_star_mul_self_eq_neg_one hc)
  obtain ⟨ν, θV, _, _, hθV⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V
  obtain ⟨ν', θ', _, _, hθ'⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V'
  obtain ⟨ν'', Θ, _, _, hΘ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.sum V')
  obtain ⟨k, hk, hΘk⟩ := hΘ.exists_norm_eq_one_apply_boxProd_sum hθV hθ'
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hθ'.ne_zero
  -- `diag(γ, 1)` is a rational point of the split space `V ⊕ V⁻`, so it fixes `Θ`.
  have hδ : fromBlocksGL ((γ : GL n E), (1 : GL n E)) ∈ unitaryGroupOf (V.sum V').gram := by
    rw [FramedHermitianSpace.gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨γ.property, one_mem _⟩
  have hg : ((V.sum V').rationalEmbedding ⟨_, hδ⟩ : GL (n ⊕ n) (InfiniteAdeleRing E) ×
      GL (n ⊕ n) 𝔸ᶠ[E]) = adelicUnitaryGroup.reindexEquiv E (Equiv.refl _) _
        (adelicUnitaryGroup.sumHom E s (-s) (V.rationalEmbedding γ, 1)) := by
    rw [FramedHermitianSpace.rationalEmbedding_sum V V' (γ' := 1) rfl, map_one,
      adelicUnitaryGroup.coe_reindexEquiv]
    simp only [Equiv.reindexGL_refl, MulEquiv.refl_apply]
  have hΘγ := IsotropicSplitting.apply_dataWeilRep_rationalEmbedding W h₄ h₇
    hΘ.isLatticeInvariant (V.doublingSplitting (IsCMField.coe_star_mul_self_eq_neg_one hc))
    ⟨_, hδ⟩ (W.boxProd (s := Sum.elim s (-s)) (e := Equiv.refl _) rfl f y)
  have hbox := dataWeilRep_boxProd W h₄ h₇ (s := Sum.elim s (-s)) (e := Equiv.refl _) rfl hg f y
  rw [hbox, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, hΘk, hΘk] at hΘγ
  -- Hence `θ_V` is invariant, and `θ` is a multiple of `θ_V`.
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hV : θV (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θV f :=
    mul_right_cancel₀ hy (mul_left_cancel₀ hk0 (by simpa only [mul_assoc] using hΘγ))
  rw [hθV.eq_smul (W.isSelfDualLattice_rationalVectors V) hθ]
  rw [_root_.smul_apply, _root_.smul_apply, hV]

include hθ in
/-- *Invariance under rational points*: a bounded form {lean}`θ` on $`\mathcal{S}(V)` invariant
under the rational vectors of {lean}`V`, for instance a theta functional, satisfies
$`\theta(\omega(\gamma) f) = \theta(f)` for every $`\gamma \in \Gamma_V`. Here {lean}`E` contains
primitive fourth and seventh roots of unity. -/
theorem apply_dataWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ γ f) = θ f := by
  rw [FramedHermitianSpace.rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hγ
  exact hθ.apply_dataWeilRep_rationalEmbedding W h₄ h₇ γ f

include hθ in
/-- *Rational points act by substitution*: for a bounded form {lean}`θ` on $`\mathcal{S}(V)`
invariant under the rational vectors of {lean}`V` and $`\gamma \in \Gamma_V`, the function
$`y \mapsto \theta(\varrho(y) f)` attached to {lean}`f` transforms as
$`\theta(\varrho(y) \omega(\gamma) f) = \theta(\varrho(\gamma^{-1} y) f)`. Here {lean}`E` contains
primitive fourth and seventh roots of unity. -/
theorem apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    θ (W.dataHeisenbergRep s y (W.dataWeilRep s h₄ h₇ γ f)) =
      θ (W.dataHeisenbergRep s (γ⁻¹ • y) f) := by
  rw [← hθ.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇ hγ (W.dataHeisenbergRep s _ f),
    dataWeilRep_dataHeisenbergRep, smul_inv_smul]

end TauCeti.ReproducingModel.IsLatticeInvariant
