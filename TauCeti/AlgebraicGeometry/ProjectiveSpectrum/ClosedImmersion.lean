/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjective graded ring homomorphisms induce closed immersions of $`\operatorname{Proj}`

A surjective homomorphism $`f` from $`A` to $`B` of $`\mathbb{N}`-graded rings preserving degrees
induces a closed immersion $`\operatorname{Proj} B \longrightarrow \operatorname{Proj} A`: the
projective spectrum of a graded quotient is a closed subscheme. On the standard chart $`D_+(s)` of
$`\operatorname{Proj} A`, for $`s` homogeneous of positive degree, the morphism
{name}`AlgebraicGeometry.Proj.map` of $`f` restricts to
$`\operatorname{Spec} B_{(f s)} \longrightarrow \operatorname{Spec} A_{(s)}`, which is
$`\operatorname{Spec}` of the induced map of homogeneous localizations, and that map is surjective
({name}`HomogeneousLocalization.Away.map_surjective_of_grade_subset_range`). Being a closed
immersion is local on the target. Since $`\operatorname{Proj}` only sees positive degrees, it
suffices that every homogeneous element of $`B` of positive degree lies in the image of $`f`; the
degree-zero part of $`B` may be larger than the image of that of $`A`.

In particular, if the degree-one part of a graded $`R`-algebra $`A` generates every homogeneous
element of positive degree, then the symmetric algebra $`\operatorname{Sym}_R M` of any module $`M`
mapping onto a generating set of degree-one elements maps onto $`A` in positive degrees
({name}`SymmetricAlgebra.gradedLift`), so $`\operatorname{Proj} A` is a closed subscheme of the
projective space $`\operatorname{Proj}(\operatorname{Sym}_R M)`. When $`M` is a finite $`R`-module,
$`\operatorname{Proj}(\operatorname{Sym}_R M)` is proper over $`\operatorname{Spec} R`
({name (scope := "TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic")}`TauCeti.SymmetricAlgebra.projToSpec`).
This is how the projective spectrum of a graded algebra generated in degree one, for instance a
section ring of a divisor on a curve after passing to a Veronese subring, becomes a closed subscheme
of a projective space. Generation is only needed in positive degrees: the degree-zero part of the
section ring $`\bigoplus_n L(nD)` over $`R = k` is the field of constants, which is larger than $`k`
when $`k` is not algebraically closed in the function field.

## Main results

* {forward}`AlgebraicGeometry.Proj.isClosedImmersion_map_of_grade_subset_range`:
  {name}`AlgebraicGeometry.Proj.map` of $`f` is a closed immersion for every graded ring
  homomorphism $`f` whose image contains every homogeneous element of positive degree.
* {forward}`AlgebraicGeometry.Proj.isClosedImmersion_map`: {name}`AlgebraicGeometry.Proj.map` of
  $`f` is a closed immersion for every surjective graded ring homomorphism $`f`.
* {forward}`AlgebraicGeometry.Proj.isClosedImmersion_map_gradedLift`: if degree-one elements
  $`f(m)`, $`m \in M`, generate every homogeneous element of positive degree of a graded
  $`R`-algebra $`A`, then $`\operatorname{Proj} A` is a closed subscheme of
  $`\operatorname{Proj}(\operatorname{Sym}_R M)`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Exercise II.3.12(a).
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
  [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- *A graded ring homomorphism surjective in positive degrees induces a closed immersion of
projective spectra*: if the image of {lean}`f : 𝒜 →+*ᵍ ℬ` contains every homogeneous element of
{lean}`ℬ` of positive degree, then {lean}`Proj.map f : Proj ℬ ⟶ Proj 𝒜` is a closed immersion. The
containment $`\mathcal{B}_+ \le \operatorname{map}_f(\mathcal{A}_+)` needed to form
{lean}`Proj.map f` always holds for such an {lean}`f`
({name}`HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range`). -/
theorem isClosedImmersion_map_of_grade_subset_range (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : ∀ i, 0 < i → (ℬ i : Set B) ⊆ Set.range f) : IsClosedImmersion (map f hf) := by
  -- the standard charts `D₊(s)`, for `s` homogeneous of positive degree, cover `Proj 𝒜`
  have hU : ⨆ s : Σ i : ℕ+, 𝒜 i, basicOpen 𝒜 (s.2 : A) = ⊤ :=
    (iSup_congr fun s ↦ (opensRange_awayι 𝒜 _ s.2.property s.1.pos).symm).trans
      (affineOpenCover 𝒜).openCover.iSup_opensRange
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU fun ⟨i, s, hs⟩ ↦ ?_
  -- over `D₊(s)`, the morphism is the restriction `D₊(f s) ⟶ D₊(s)`
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := map_preimage_basicOpen f hf s)
      (P := @IsClosedImmersion)]
  -- in the charts `D₊(f s) ≅ Spec B_{(f s)}` and `D₊(s) ≅ Spec A_{(s)}`, it is `Spec` of the
  -- induced map of homogeneous localizations
  have key : (basicOpenIsoSpec ℬ (f s) (Graded.map_mem f hs) i.pos).inv ≫
      (map f hf).resLE (basicOpen 𝒜 s) (basicOpen ℬ (f s)) (map_preimage_basicOpen f hf s).ge ≫
        (basicOpenIsoSpec 𝒜 s hs i.pos).hom = Spec.map (CommRingCat.ofHom (Away.map f s)) := by
    rw [← cancel_mono (awayι 𝒜 s hs i.pos), ← awayι_comp_map f hf i.pos s hs,
      ← basicOpenIsoSpec_inv_ι, ← basicOpenIsoSpec_inv_ι, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (Away.map_surjective_of_grade_subset_range hsurj hs i.pos)
  rw [← key, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at this
  exact this

/-- *A surjective graded ring homomorphism induces a closed immersion of projective spectra*: if
{lean}`f : 𝒜 →+*ᵍ ℬ` is surjective, then {lean}`Proj.map f : Proj ℬ ⟶ Proj 𝒜` is a closed immersion.
The containment $`\mathcal{B}_+ \le \operatorname{map}_f(\mathcal{A}_+)` needed to form
{lean}`Proj.map f` always holds for a surjective {lean}`f`
({name}`HomogeneousIdeal.irrelevant_le_map_of_surjective`). -/
theorem isClosedImmersion_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : Function.Surjective f) : IsClosedImmersion (map f hf) :=
  isClosedImmersion_map_of_grade_subset_range f hf fun _ _ ↦ hsurj.range_eq ▸ Set.subset_univ _

/-- *A graded algebra generated in degree one is a closed subscheme of a projective space*: if
{lean}`f : M →ₗ[R] 𝒜 1` is a linear map whose values generate every homogeneous element of positive
degree of the graded {lean}`R`-algebra {lean}`A` as an {lean}`R`-algebra, then the projective
spectrum of {lean}`A` is a closed subscheme of $`\operatorname{Proj}(\operatorname{Sym}_R M)`, via
the morphism induced by the graded lift $`\operatorname{Sym}_R M \to A` of {lean}`f`. -/
theorem isClosedImmersion_map_gradedLift {R M : Type u} [CommRing R] [AddCommMonoid M]
    [Module R M] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {f : M →ₗ[R] 𝒜 1}
    (hf : ∀ i, 0 < i → (𝒜 i : Set A) ⊆ Algebra.adjoin R (Set.range fun m ↦ (f m : A))) :
    IsClosedImmersion (map (SymmetricAlgebra.gradedLift R 𝒜 f)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f))) :=
  isClosedImmersion_map_of_grade_subset_range _ _ fun i hi ↦
    (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f)

end AlgebraicGeometry.Proj
