/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank of a finite flat morphism is the degree of its function-field extension

For a finite flat affine morphism with integral target, the rank at every target point equals
the dimension after passing to compatible fraction rings. When the source is also integral,
these fraction rings are fields, and the dimension is the function-field extension degree.

Globally, let $`f : X \longrightarrow Y` be a finite flat dominant morphism of integral schemes, and
$`f^* : K(Y) \longrightarrow K(X)` its pullback of rational functions
({name}`AlgebraicGeometry.Scheme.Hom.functionFieldMap`). Then the rank of $`f` at every point of
$`Y` is the degree $`[K(X) : f^* K(Y)]`. In particular the rank is constant, with no noetherian or
finite presentation hypothesis. For instance, a finite dominant morphism from an integral scheme to
an integral curve smooth over a field is flat
({name (scope := "TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant")}`AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_smooth`),
so its constant fibre length is the degree of its function-field extension.

The local rank is Mathlib's
{name (full := AlgebraicGeometry.Scheme.Hom.finrank)}`Scheme.Hom.finrank`. Over an affine open $`U`
of $`Y`, whose preimage is affine because $`f` is finite, Mathlib's fibre-rank calculation for
finite flat modules over a domain identifies it with the rank of $`\Gamma(X, f^{-1} U)` over
$`\Gamma(Y, U)`. For any dominant affine morphism of integral schemes, flat or not, that rank is
$`[K(X) : f^* K(Y)]`
({name}`AlgebraicGeometry.Scheme.Hom.finrank_appLE_eq_finrank_fieldRange_functionFieldMap`): both
coordinate rings are domains whose fraction fields are the function fields, and $`f^*` extends the
map of coordinate rings.

The degree is stated as the dimension of $`K(X)` over the subfield $`f^* K(Y)`, as for the degree of
an isogeny of Weierstrass curves
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree")}`TauCeti.Isogeny.degree`).
This avoids putting an algebra structure on $`K(X)` over $`K(Y)`, which would clash with
{name}`Algebra.id` for an endomorphism.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.finrank_SpecMap_eq_finrank_fractionRing`: the affine
  statement, for any compatible fraction rings.
* {forward}`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`: the rank
  of a finite flat dominant morphism of integral schemes is the degree $`[K(X) : f^* K(Y)]` at every
  point.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA).
-/

public section

open AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry

/-- The rank of a finite flat affine morphism with integral target is the dimension after passing to
fraction rings. If {lean}`S` is a domain, {lean}`K` and {lean}`L` are fields and this is the degree
of the induced function-field extension. The scalar towers record compatibility with the map of
coordinate rings. -/
theorem finrank_SpecMap_eq_finrank_fractionRing
    {R S : Type u} {K : Type v} {L : Type w}
    [CommRing R] [IsDomain R] [CommRing S]
    [CommRing K] [CommRing L] [Algebra R S] [Algebra R K] [Algebra S L]
    [Algebra R L] [Module K L] [IsScalarTower R K L] [IsScalarTower R S L]
    [IsFractionRing R K] [IsFractionRing S L] [Module.Flat R S] [Module.Finite R S]
    (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).finrank p = Module.finrank K L := by
  rw [Scheme.Hom.finrank_SpecMap_algebraMap]
  exact ((Module.rankAtStalk_eq p).trans p.asIdeal.finrank_fiber_eq_finrank).trans
    (IsFractionRing.finrank_eq R K S L).symm

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

open CategoryTheory

variable {X Y : Scheme.{u}}

/-- *The rank of a finite flat morphism is its function-field degree.* For a finite flat dominant
morphism $`f : X \longrightarrow Y` of integral schemes, the rank of {lean}`f` at every point of
{lean}`Y` is the degree $`[K(X) : f^* K(Y)]` of the function field of {lean}`X` over the image of
the pullback of rational functions $`f^*` ({name}`Scheme.Hom.functionFieldMap`). In particular the
rank is constant. -/
theorem Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap (f : X ⟶ Y) [IsIntegral X]
    [IsIntegral Y] [IsFinite f] [Flat f] [IsDominant f] (y : Y) :
    f.finrank y = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  -- Over `U`, the morphism `f` is the spectrum of the finite flat map of coordinate rings `φ`.
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Finite := by
    rw [← f.app_eq_appLE]; exact f.finite_app U hU
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Flat := f.flat_appLE hU hV le_rfl
  set φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  obtain ⟨p, rfl⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  rw [f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU p,
    ← f.finrank_appLE_eq_finrank_fieldRange_functionFieldMap hU]
  algebraize [φ.hom]
  have : p.asIdeal.IsPrime := p.isPrime
  -- `φ` is the `algebraMap` of the algebra structure it defines, so `Spec.map φ` is the morphism
  -- whose rank at `p` is the rank of the fibre of `Γ(X, f⁻¹ U)`, constant over the domain
  -- `Γ(Y, U)`.
  exact (Scheme.Hom.finrank_SpecMap_algebraMap _ _ p).trans
    ((Module.rankAtStalk_eq p).trans (Ideal.finrank_fiber_eq_finrank p.asIdeal))

end AlgebraicGeometry
