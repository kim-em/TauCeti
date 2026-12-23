/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
import scripts.DocRoles

set_option doc.verso true

/-!
# Good reduction of abelian varieties

Let $`K` be a field that is an algebra over a commutative ring $`R`; in the arithmetic application
$`R` is a discrete valuation ring with fraction field $`K`, or the local ring of a Dedekind scheme
at a closed point. An abelian variety $`A` over $`K` has *good reduction* over $`R`
({forward}`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel`) when it extends to an abelian
scheme over $`\operatorname{Spec} R`: there is an abelian scheme $`\mathcal{A}` over
$`\operatorname{Spec} R`, that is, a group scheme whose structure morphism is proper and smooth with
geometrically connected fibres, together with an isomorphism over $`\operatorname{Spec} K` between
the base change $`\mathcal{A} \times_{\operatorname{Spec} R} \operatorname{Spec} K` and $`A`. When
$`R` is a domain with fraction field $`K`, this base change is the generic fibre of $`\mathcal{A}`.

Over a discrete valuation ring such an abelian scheme is the Néron model of $`A`
(Bosch–Lütkebohmert–Raynaud, §1.2, Proposition 8), so this is the predicate that separates good
reduction from the degenerations measured by the special fibre of the Néron model. It is a property
of the abelian variety only up to isomorphism of the underlying schemes over
$`\operatorname{Spec} K` ({forward}`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel.of_iso`):
the marking is not required to respect the group laws.

For elliptic curves, an integral Weierstrass equation whose discriminant is a unit gives such an
abelian scheme, the projective model of the equation over $`\operatorname{Spec} R`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GoodReduction")}`WeierstrassCurve.hasGoodModel_toAbelianVariety`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel` $`R` $`A`: the abelian variety
  $`A` over $`K` extends to an abelian scheme over $`\operatorname{Spec} R`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_iff`: unbundled form of the
  predicate, as a smooth proper group object of
  {forward_lean (ns := AlgebraicGeometry)}`CategoryTheory.Over (Spec R)` with geometrically
  connected fibres whose base change to $`\operatorname{Spec} K` is isomorphic to $`A`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel.of_iso` and
  {forward}`TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_congr`: the predicate is invariant
  under isomorphisms of the underlying schemes over $`\operatorname{Spec} K`, in particular under
  isomorphisms of abelian varieties.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 8.
* J.-P. Serre and J. Tate, _Good reduction of abelian varieties_, Ann. of Math. 88 (1968),
  492–517, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] (R : Type u) [CommRing R] [Algebra R K]

/-- *Good reduction of an abelian variety.* An abelian variety {lean}`A` over a field {lean}`K` has
good reduction over a ring {lean}`R` with {lean}`Algebra R K` when it extends to an abelian scheme
over $`\operatorname{Spec} R`: there is an abelian scheme $`\mathcal{A}` over
$`\operatorname{Spec} R` whose base change to $`\operatorname{Spec} K`, the pullback of
$`\mathcal{A}` along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, is isomorphic
over $`\operatorname{Spec} K` to {lean}`A`. When {lean}`R` is a domain with fraction field
{lean}`K`, this base change is the generic fibre of $`\mathcal{A}`. -/
def HasGoodModel (A : AbelianVariety K) : Prop :=
  ∃ 𝒜 : AbelianScheme (Spec (.of R)),
    Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒜.toOver ≅
      A.toOver)

/-- The defining property of good reduction: an abelian scheme over $`\operatorname{Spec} R` whose
base change to $`\operatorname{Spec} K` is isomorphic to {lean}`A`. -/
theorem hasGoodModel_def (A : AbelianVariety K) :
    A.HasGoodModel R ↔ ∃ 𝒜 : AbelianScheme (Spec (.of R)),
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒜.toOver ≅
        A.toOver) :=
  Iff.rfl

/-- *Unbundled form of good reduction.* An abelian variety {lean}`A` over {lean}`K` has good
reduction over {lean}`R` exactly when there is an object $`X` of {forward_lean}`Over (Spec R)` whose
structure morphism is smooth, proper and has geometrically connected fibres, which carries a
group-object structure, and whose base change to $`\operatorname{Spec} K` is isomorphic to {lean}`A`
over $`\operatorname{Spec} K`. -/
theorem hasGoodModel_iff (A : AbelianVariety K) :
    A.HasGoodModel R ↔ ∃ X : Over (Spec (.of R)),
      Smooth X.hom ∧ IsProper X.hom ∧ GeometricallyConnected X.hom ∧ Nonempty (GrpObj X) ∧
        Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X ≅
          A.toOver) := by
  refine ⟨fun ⟨𝒜, e⟩ ↦ ⟨𝒜.toOver, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩, e⟩,
    fun ⟨X, hs, hp, hc, ⟨g⟩, e⟩ ↦ ⟨⟨X, g, hp, hs, hc⟩, e⟩⟩

variable {R}

/-- Good reduction is invariant under isomorphisms of the underlying schemes over
$`\operatorname{Spec} K`; the isomorphism need not respect the group laws. -/
theorem HasGoodModel.of_iso {A B : AbelianVariety K} (h : A.HasGoodModel R)
    (e : A.toOver ≅ B.toOver) : B.HasGoodModel R :=
  let ⟨𝒜, ⟨e'⟩⟩ := h
  ⟨𝒜, ⟨e' ≪≫ e⟩⟩

/-- Isomorphic abelian varieties have good reduction over {lean}`R` simultaneously. -/
theorem hasGoodModel_congr {A B : AbelianVariety K} (e : A ≅ B) :
    A.HasGoodModel R ↔ B.HasGoodModel R :=
  ⟨fun h ↦ h.of_iso (isoToOver e), fun h ↦ h.of_iso (isoToOver e).symm⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
