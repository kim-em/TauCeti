/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.Algebra.Group.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate modules of isogenies

An isogeny $`f : A \longrightarrow B` of degree $`d` has a quasi-inverse $`g : B \longrightarrow A`
with $`f \gg g = [d]` and $`g \gg f = [d]`. On integral Tate modules, $`T_{\mathcal{l}} g` therefore
inverts $`T_{\mathcal{l}} f` up to multiplication by $`d`. Since $`T_{\mathcal{l}} A` is
torsion-free over $`\mathbb{Z}_{\mathcal{l}}`, this gives:

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tateMap_injective)}`AbelianVariety.IsIsogeny.tateMap_injective`:
  $`T_{\mathcal{l}} f` is injective;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.nsmul_mem_range_tateMap)}`AbelianVariety.IsIsogeny.nsmul_mem_range_tateMap`:
  the image of $`T_{\mathcal{l}} f` contains $`d \cdot T_{\mathcal{l}} B`;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tateMap_bijective)}`AbelianVariety.IsIsogeny.tateMap_bijective`:
  if $`\mathcal{l}` does not divide $`d`, then $`T_{\mathcal{l}} f` is bijective, and
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tateEquiv)}`AbelianVariety.IsIsogeny.tateEquiv`
  is the resulting $`\mathbb{Z}_{\mathcal{l}}`-linear equivalence
  $`T_{\mathcal{l}} A \simeq T_{\mathcal{l}} B`;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tateMap_baseChange_bijective_of_isUnit)}`AbelianVariety.IsIsogeny.tateMap_baseChange_bijective_of_isUnit`:
  $`T_{\mathcal{l}} f` becomes bijective after extending scalars to any (not necessarily
  commutative) $`\mathbb{Z}_{\mathcal{l}}`-algebra in which $`d` is a unit;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tateMap_baseChange_bijective)}`AbelianVariety.IsIsogeny.tateMap_baseChange_bijective`:
  in particular, for every isogeny, the induced map $`V_{\mathcal{l}} A \to V_{\mathcal{l}} B` on
  the rational Tate modules $`V_{\mathcal{l}} = \mathbb{Q}_{\mathcal{l}} \otimes T_{\mathcal{l}}` is
  bijective.

These statements make no assumption relating $`\mathcal{l}` to the characteristic of the base field.

## References

* J. S. Milne, _Abelian Varieties_ (2008), Chapter I, Remark 8.6 and §10.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- For an isogeny {lean}`f` of degree $`d` there is a homomorphism $`g` in the reverse direction
whose Tate map inverts that of {lean}`f` up to multiplication by $`d`, on both sides. -/
theorem IsIsogeny.exists_tateMap_comp_eq_nsmul {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A, tateMap ℓ g ∘ₗ tateMap ℓ f = deg f • LinearMap.id ∧
      tateMap ℓ f ∘ₗ tateMap ℓ g = deg f • LinearMap.id := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_comp_eq_mulBy_deg
  refine ⟨g, ?_, ?_⟩
  · rw [← tateMap_comp, hfg, tateMap_mulBy, natCast_zsmul]
  · rw [← tateMap_comp, hgf, tateMap_mulBy, natCast_zsmul]

/-- *The Tate map of an isogeny is injective.* -/
theorem IsIsogeny.tateMap_injective {f : A ⟶ B} (hf : IsIsogeny f) :
    Function.Injective (tateMap ℓ f) := by
  obtain ⟨g, hgf, -⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  have := HasUniqueDiv.of_isTorsionFree ℤ_[ℓ] (A.tateModule ℓ)
  exact .of_comp_eq_nsmul (v := tateMap ℓ g) (deg_pos hf).ne' (LinearMap.congr_fun hgf)
    Function.injective_id

/-- The image of the Tate map of an isogeny {lean}`f` contains the multiples by the degree of
{lean}`f`. -/
theorem IsIsogeny.nsmul_mem_range_tateMap {f : A ⟶ B} (hf : IsIsogeny f)
    (y : B.tateModule ℓ) : deg f • y ∈ LinearMap.range (tateMap ℓ f) := by
  obtain ⟨g, -, hfg⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  exact ⟨tateMap ℓ g y, by
    rw [← LinearMap.comp_apply, hfg, LinearMap.smul_apply, LinearMap.id_apply]⟩

/-- *The Tate map of an isogeny of degree prime to {lean}`ℓ` is bijective.* -/
theorem IsIsogeny.tateMap_bijective {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    Function.Bijective (tateMap ℓ f) := by
  refine ⟨hf.tateMap_injective ℓ, fun y ↦ ?_⟩
  have hu : IsUnit (deg f : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hℓ
  apply (Submodule.smul_mem_iff_of_isUnit (LinearMap.range (tateMap ℓ f)) hu).mp
  simpa only [Nat.cast_smul_eq_nsmul] using hf.nsmul_mem_range_tateMap ℓ y

/-- The $`\mathbb{Z}_{\mathcal{l}}`-linear equivalence of integral Tate modules induced by an
isogeny of degree prime to {lean}`ℓ`. -/
noncomputable def IsIsogeny.tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] B.tateModule ℓ :=
  LinearEquiv.ofBijective (tateMap ℓ f) (hf.tateMap_bijective ℓ hℓ)

/-- The equivalence induced by an isogeny of degree prime to {lean}`ℓ` is its Tate map. -/
@[simp]
theorem IsIsogeny.tateEquiv_apply {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f)
    (x : A.tateModule ℓ) : hf.tateEquiv ℓ hℓ x = tateMap ℓ f x := by
  rw [tateEquiv, LinearEquiv.ofBijective_apply]

/-- The underlying linear map of the equivalence induced by an isogeny of degree prime to {lean}`ℓ`
is its Tate map. -/
@[simp]
theorem IsIsogeny.toLinearMap_tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    (hf.tateEquiv ℓ hℓ).toLinearMap = tateMap ℓ f :=
  LinearMap.ext (hf.tateEquiv_apply ℓ hℓ)

/-- The Tate map of an isogeny becomes bijective after extending scalars to any
$`\mathbb{Z}_{\mathcal{l}}`-algebra in which the degree of the isogeny is a unit. -/
theorem IsIsogeny.tateMap_baseChange_bijective_of_isUnit {f : A ⟶ B} (hf : IsIsogeny f)
    (R : Type*) [Semiring R] [Algebra ℤ_[ℓ] R] (hu : IsUnit (deg f : R)) :
    Function.Bijective ((tateMap ℓ f).baseChange R) := by
  obtain ⟨g, hgf, hfg⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at hgf hfg
  exact LinearMap.baseChange_bijective_of_comp_eq_smul hgf hfg R (by rwa [map_natCast])
    (by rwa [map_natCast])

/-- *An isogeny induces an isomorphism of rational Tate modules.* The map
$`F \otimes T_{\mathcal{l}} A \to F \otimes T_{\mathcal{l}} B` induced by an isogeny is bijective
for every division ring {lean}`F` of characteristic zero over $`\mathbb{Z}_{\mathcal{l}}`; for
$`F = \mathbb{Q}_{\mathcal{l}}` this is the map $`V_{\mathcal{l}} A \to V_{\mathcal{l}} B`. -/
theorem IsIsogeny.tateMap_baseChange_bijective {f : A ⟶ B} (hf : IsIsogeny f)
    (F : Type*) [DivisionRing F] [CharZero F] [Algebra ℤ_[ℓ] F] :
    Function.Bijective ((tateMap ℓ f).baseChange F) :=
  hf.tateMap_baseChange_bijective_of_isUnit ℓ F <|
    (Nat.cast_ne_zero.2 (deg_pos hf).ne').isUnit

end TauCeti.AlgebraicGeometry.AbelianVariety
