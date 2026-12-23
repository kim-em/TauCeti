/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FieldProduct
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Detection
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Degree-one cohomology of a product over a field is detected on two slices

Let $`K` be a field and $`P = X \times_K B` a product of schemes over $`K`, with projections
$`\mathit{pX} : P \longrightarrow X` and $`\pi : P \longrightarrow B`. Suppose that $`X` is
quasi-compact and quasi-separated over $`K` and that $`X` and $`B` have only constant global
functions, $`\Gamma(X, \mathcal{O}) = K = \Gamma(B, \mathcal{O})`. Consider two slices of $`P`:

* a section $`\mathit{sX} : X \longrightarrow P` of $`\mathit{pX}` lying over a $`K`-point $`b_0` of
  $`B`, that is, $`X \times \{b_0\}`;
* a section $`\mathit{sB} : B \longrightarrow P` of $`\pi`, for instance $`\{x_0\} \times B` for a
  $`K`-point $`x_0` of $`X`.

Then a class in $`H^1(P, \mathcal{O}_P)` whose pullbacks along $`\mathit{sX}` and $`\mathit{sB}`
both vanish is zero ({forward}`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero`).
Equivalently, the map
$`H^1(X \times_K B, \mathcal{O}) \longrightarrow H^1(X, \mathit{sX}^* \mathcal{O}) \times H^1(B, \mathit{sB}^* \mathcal{O})`
is injective
({forward}`CategoryTheory.IsPullback.cohomologyPullback_prod_cohomologyPullback_injective`). Both
hypotheses on global functions hold for proper geometrically integral schemes over $`K`
({forward}`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral`).

This is the injectivity half of the Künneth decomposition
$`H^1(X \times_K B, \mathcal{O}) \cong H^1(X, \mathcal{O}) \oplus H^1(B, \mathcal{O})`. It is the
input of the deformation step in the theorem of the cube over a field: the obstruction to extending
a trivialization of a line bundle on $`X \times_K B \times_K \operatorname{Spec} R` over a small
extension of an Artinian ring $`R` is a class in $`H^1(X \times_K B, \mathcal{O})`, and it vanishes
because it vanishes on the slices through the base points.

The proof combines two facts. By flat base change, a class which is trivial on the slice
$`\mathit{sX}` restricts to zero over $`\pi^{-1} V` for every affine open $`V` of $`B`
({name}`CategoryTheory.IsPullback.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero`). Since
$`\Gamma(X, \mathcal{O}) = K`, every function on $`\pi^{-1} W` is pulled back from $`W`
({name}`TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop`), so a class trivial over
the affine opens of $`B` and along the section $`\mathit{sB}` is zero
({name (full := AlgebraicGeometry.Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_section_of_cohomologyPullback_eq_zero)}`Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_section_of_cohomologyPullback_eq_zero`,
in the namespace AlgebraicGeometry).

## References

* D. Mumford, _Abelian Varieties_, §5, the Künneth formula for $`H^1(X \times Y, \mathcal{O})` and
  its use in the theorem of the cube.
* [The Stacks Project, Tag 0BF1](https://stacks.math.columbia.edu/tag/0BF1) and
  [Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {b : B ⟶ Spec (.of K)} {pX : P ⟶ X} {π : P ⟶ B}

/-- *$`H^1` of a product over a field is detected on two slices.* Let $`P = X \times_K B`, where
{lean}`X` is quasi-compact and quasi-separated over the field {lean}`K` and {lean}`X` and {lean}`B`
have only constant global functions. Let {lean}`sX : X ⟶ P` be a section of the first projection
lying over a {lean}`K`-point {lean}`b₀` of {lean}`B`, and {lean}`sB : B ⟶ P` a section of the second
projection. A class in $`H^1(P, \mathcal{O}_P)` whose pullbacks along {lean}`sX` and {lean}`sB`
vanish is zero.
-/
theorem eq_zero_of_cohomologyPullback_eq_zero
    (H : IsPullback pX π f b) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hb : Function.Surjective b.appTop) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {c : Cohomology (𝟙_ P.Modules) 1}
    (hcX : sX.cohomologyPullback _ 1 c = 0) (hcB : sB.cohomologyPullback _ 1 c = 0) : c = 0 := by
  -- If `X` is empty so is `P`, and there is nothing to prove. Otherwise `Γ(X, 𝒪)` is a nonzero
  -- ring, so `K ⟶ Γ(X, 𝒪)` is injective and hence an isomorphism.
  obtain _ | _ := isEmpty_or_nonempty X
  · have : IsEmpty P := ⟨fun x ↦ isEmptyElim (pX x)⟩
    exact (subsingleton_cohomology_of_isEmpty _ 1).elim _ _
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have hinj : Function.Injective f.appTop :=
    .of_comp_right ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.injective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hf⟩
  -- Transport `c` to the pullback of `𝒪_X` along `pX`, where the slice lemma applies.
  let e := pullbackObjUnitIso pX
  let c₀ := (cohomologyOnTopIso (𝟙_ P.Modules) 1).inv c
  let c' := cohomologyOnMap e.inv 1 ⊤ c₀
  have hc' : sX.cohomologyOnPullback _ 1 ⊤ c' = 0 := by
    have h₁ : sX.cohomologyOnPullback (𝟙_ P.Modules) 1 ⊤ c₀ = 0 :=
      (sX.cohomologyOnPullback_cohomologyOnTopIso_inv_eq_zero_iff _ 1 c).2 hcX
    have h₂ := ConcreteCategory.congr_hom
      (sX.cohomologyOnMap_comp_cohomologyOnPullback e.inv 1 ⊤) c₀
    simp only [ConcreteCategory.comp_apply] at h₂
    rw [h₂, h₁, map_zero]
  -- The class vanishes over `π⁻¹ V` for every affine open `V` of `B`, by flat base change.
  have hV (V : B.affineOpens) : cohomologyOnRes (𝟙_ P.Modules) 1 (le_top : π ⁻¹ᵁ V ≤ ⊤) c₀ = 0 := by
    have h := H.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero (𝟙_ X.Modules) 1 hb hsX
      hsXb hc' V.property
    have h' := congrArg (cohomologyOnMap e.hom 1 (π ⁻¹ᵁ (V : B.Opens))) h
    rw [map_zero, cohomologyOnMap_cohomologyOnRes] at h'
    rw [← h']
    simp only [c', ← ConcreteCategory.comp_apply, ← cohomologyOnMap_comp, Iso.inv_hom_id,
      cohomologyOnMap_id, ConcreteCategory.id_apply]
  -- Every function on `π⁻¹ W` comes from `W`, so the section `sB` detects the remaining class.
  have (W : B.Opens) := TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop H W
  exact sB.eq_zero_of_cohomologyOnRes_eq_zero_of_section_of_cohomologyPullback_eq_zero hsB
    (fun V : B.affineOpens ↦ (V : B.Opens)) (iSup_affineOpens_eq_top B)
    (fun _ _ ↦ (ConcreteCategory.bijective_of_isIso (π.app _)).2) c hV hcB

/-- *$`H^1` of a product over a field injects into the cohomology of two slices.* With {lean}`P`,
{lean}`sX` and {lean}`sB` as in
{name}`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero`, the pair of pullbacks
$`H^1(P, \mathcal{O}_P) \longrightarrow H^1(X, \mathit{sX}^* \mathcal{O}_P) \times H^1(B, \mathit{sB}^* \mathcal{O}_P)`
is injective. -/
theorem cohomologyPullback_prod_cohomologyPullback_injective
    (H : IsPullback pX π f b) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hb : Function.Surjective b.appTop) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) :
    Function.Injective ((sX.cohomologyPullback (𝟙_ P.Modules) 1).prod
      (sB.cohomologyPullback (𝟙_ P.Modules) 1)) :=
  (injective_iff_map_eq_zero _).2 fun _ hc ↦
    H.eq_zero_of_cohomologyPullback_eq_zero hf hb hsX hsXb hsB (congrArg (·.1) hc)
      (congrArg (·.2) hc)

/-- *$`H^1` of a product of proper geometrically integral schemes is detected on two slices.* Let
$`P = X \times_K B` with {lean}`X` and {lean}`B` universally closed and geometrically integral over
the field {lean}`K` (for instance proper and geometrically integral) and {lean}`X` quasi-separated,
{lean}`sX : X ⟶ P` a section of the first projection lying over a {lean}`K`-point of {lean}`B`, and
{lean}`sB : B ⟶ P` a section of the second projection. A class in $`H^1(P, \mathcal{O}_P)` whose
pullbacks along {lean}`sX` and {lean}`sB` vanish is zero. -/
theorem eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral
    (H : IsPullback pX π f b) [UniversallyClosed f] [QuasiSeparated f] [GeometricallyIntegral f]
    [UniversallyClosed b] [GeometricallyIntegral b] {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {c : Cohomology (𝟙_ P.Modules) 1} (hcX : sX.cohomologyPullback _ 1 c = 0)
    (hcB : sB.cohomologyPullback _ 1 c = 0) : c = 0 := by
  have : IsIso f.appTop := f.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have : IsIso b.appTop := b.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  exact H.eq_zero_of_cohomologyPullback_eq_zero (ConcreteCategory.bijective_of_isIso f.appTop).2
    (ConcreteCategory.bijective_of_isIso b.appTop).2 hsX hsXb hsB hcX hcB

end CategoryTheory.IsPullback
