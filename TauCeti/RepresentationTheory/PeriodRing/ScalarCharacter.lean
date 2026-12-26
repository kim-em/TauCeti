/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.RingTheory.TensorProduct.MulRight
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissibility and linear Frobenius action for scalar characters with a unit period

Let $`B` be a commutative $`F`-algebra (such as $`B_{\max}`), $`T` a commutative $`R`-algebra over
$`F`, and $`\rho` (a {name}`Representation` over $`F` of $`G` on $`T`) a representation acting on
$`T` by scalars $`a : G \to R` along a filter $`l` on $`G` (a {name}`Filter`). If $`B \otimes_{F} T`
admits a unit period $`z` on which $`G` acts via an inverse scalar $`b : G \to R` along $`l`, then
$`(1 \otimes x) \cdot z` lies in $`\operatorname{periodInvariantsFilter}_{\rho}(B, E, l)`
({forward (full := Representation.one_tmul_mul_mem_periodInvariantsFilter)}`one_tmul_mul_mem_periodInvariantsFilter`),
making $`\operatorname{periodComparisonFilter}_{\rho}(B, E, l)` and
$`\operatorname{periodComparison}_{\rho}(B, E)` surjective
({forward (full := Representation.periodComparisonFilter_surjective_of_unit_period)}`periodComparisonFilter_surjective_of_unit_period`,
{forward (full := Representation.periodComparison_surjective_of_unit_period)}`periodComparison_surjective_of_unit_period`).
When $`B` is a regular period ring ({name}`TauCeti.IsRegularPeriodRing`), injectivity of
$`\operatorname{periodComparison}_{\rho}(B, E)` combines with surjectivity to give full bijectivity
({forward (full := Representation.periodComparison_bijective_of_unit_period)}`periodComparison_bijective_of_unit_period`).
If $`\varphi` (an $`F`-algebra homomorphism ({name}`AlgHom`) from $`B` to $`B`) fixes $`z` and $`f`
acts by $`c : R`, then $`\operatorname{periodLinearExt}_{\rho}` of $`\varphi \otimes f` equals the
{name}`LinearMap.baseChange` to $`B` of the $`F`-linear map $`x \mapsto c \cdot x` on $`T`
({name}`Algebra.lsmul`) and is annihilated by $`X - C(c)`
({forward (full := Representation.periodLinearExt_eq_lsmul_baseChange_of_unit_period)}`periodLinearExt_eq_lsmul_baseChange_of_unit_period`,
{forward (full := Representation.eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period)}`eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period`).

## References

* B. Conrad, _Lifting global representations with local properties_ (preprint, 2011), Appendix B.
* J.-P. Serre, _Abelian $`\mathcal{l}`-adic representations and elliptic curves_ (1968), III,
  Appendix.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/Characters.lean][Characters] (the source's lemma that
$`(1 \otimes x) \cdot z` lies in $`D_{\mathrm{cris}}`, the source's potential crystallinity
criterion from a period, the source's lemma that $`X - C(c)` annihilates the action for an
unramified character).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
-/

public section

open Filter Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace Representation

section Admissible

variable {F G : Type*} (B E : Type*) {R T : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring R] [CommRing T] [Algebra F T] [Algebra R T] {ρ : Representation F G T}

/-- If {lean}`ρ` acts by $`a : G \to R` along {lean}`l`, $`a(g) \cdot b(g) = 1` along {lean}`l`, and
$`g` multiplies {lean}`z` by $`1 \otimes b g \cdot 1` along {lean}`l`, then every
$`(1 \otimes x) \cdot z` lies in {lean}`ρ.periodInvariantsFilter B E l`. -/
theorem one_tmul_mul_mem_periodInvariantsFilter {l : Filter G} {a b : G → R} {z : B ⊗[F] T}
    (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x) (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) (x : T) :
    (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff]
  filter_upwards [hρ, hab, hz] with g hρg habg hzg
  rw [periodAction_apply, Algebra.TensorProduct.tensorMap_one_tmul_mul_of_smul hρg, hzg]
  have hba : b g * a g = 1 := (mul_comm _ _).trans habg
  simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, hba]

/-- Comparison-map surjectivity along {lean}`l` for a scalar representation {lean}`ρ` admitting a
unit period $`z \in B \otimes_{F} T` with inverse scalar action along {lean}`l`. -/
theorem periodComparisonFilter_surjective_of_unit_period {l : Filter G} {a b : G → R}
    {z : B ⊗[F] T} (hz_unit : IsUnit z) (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x)
    (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  rw [periodComparisonFilter_surjective_iff_span_eq_top]
  refine top_unique
    ((Algebra.TensorProduct.span_range_one_tmul_mul_eq_top hz_unit).ge.trans
      (Submodule.span_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact one_tmul_mul_mem_periodInvariantsFilter B E hρ hab hz x

/-- Global comparison-map surjectivity for a scalar representation admitting a unit period. -/
theorem periodComparison_surjective_of_unit_period {a b : G → R} {z : B ⊗[F] T}
    (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x) (hab : ∀ g, a g * b g = 1)
    (hz : ∀ g, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparison B E) :=
  (ρ.periodComparisonFilter_surjective_top_iff).mp <|
    periodComparisonFilter_surjective_of_unit_period B E hz_unit
      (Eventually.of_forall hρ) (Eventually.of_forall hab) (Eventually.of_forall hz)

/-- Over a regular period ring {lean}`B`, a scalar representation admitting a unit period is
{lean}`B`-admissible (the comparison map {lean}`ρ.periodComparison B E` is bijective). -/
theorem periodComparison_bijective_of_unit_period {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (h : TauCeti.IsRegularPeriodRing F E G B)
    {a b : G → R} {z : B ⊗[F] T} (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x)
    (hab : ∀ g, a g * b g = 1)
    (hz : ∀ g, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Bijective (ρ.periodComparison B E) :=
  ⟨ρ.periodComparison_injective h,
    periodComparison_surjective_of_unit_period B E hz_unit hρ hab hz⟩

/-- If a unit $`z \in B \otimes_{F} T` has $`(1 \otimes x) \cdot z \in D_B(T)` for all $`x` and is
fixed by {lean}`φ`, and {lean}`f` acts as scalar multiplication by {lean}`c`, then
$`\operatorname{periodLinearExt}_{\rho}` of $`\varphi \otimes f` equals
{lean}`(Algebra.lsmul F F T c).baseChange B`. -/
theorem periodLinearExt_eq_lsmul_baseChange_of_unit_period [Algebra F R] [IsScalarTower F R T]
    {z : B ⊗[F] T} (hz_unit : IsUnit z)
    (hz_mem : ∀ x : T, (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariants B E)
    (hbij : Function.Bijective (ρ.periodComparison B E)) {φ : B →ₐ[F] B} {f : Module.End F T}
    {c : R} (hf : ∀ x, f x = c • x) (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x ∈
      ρ.periodInvariants B E) (hφz : φ.toLinearMap.rTensor T z = z) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) =
      (Algebra.lsmul F F T c).baseChange B :=
  Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period hf hz_unit hφz fun x ↦ by
    rw [ρ.periodLinearExt_apply_coe hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) ⟨_, hz_mem x⟩,
      periodInvariantsEnd_apply_coe]

/-- Under the hypotheses of {name}`periodLinearExt_eq_lsmul_baseChange_of_unit_period` over rings,
{lean}`X - C c` annihilates $`\operatorname{periodLinearExt}_{\rho}` of $`\varphi \otimes f`. -/
theorem eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period {R : Type*} [CommRing R] [Algebra F R]
    [Algebra R T] [IsScalarTower F R T] {z : B ⊗[F] T} (hz_unit : IsUnit z)
    (hz_mem : ∀ x : T, (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariants B E)
    (hbij : Function.Bijective (ρ.periodComparison B E)) {φ : B →ₐ[F] B} {f : Module.End F T}
    {c : R} (hf : ∀ x, f x = c • x) (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x ∈
      ρ.periodInvariants B E) (hφz : φ.toLinearMap.rTensor T z = z) :
    (X - C c).eval₂ ((Module.End.baseChangeHom F B T).comp (Algebra.lsmul F F T)).toRingHom
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0 :=
  Algebra.TensorProduct.eval₂_X_sub_C_eq_zero_of_unit_period hf hz_unit hφz fun x ↦ by
    rw [ρ.periodLinearExt_apply_coe hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) ⟨_, hz_mem x⟩,
      periodInvariantsEnd_apply_coe]

end Admissible

end Representation
