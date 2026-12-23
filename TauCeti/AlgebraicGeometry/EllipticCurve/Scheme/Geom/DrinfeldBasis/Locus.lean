/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Being a Drinfeld basis is a closed condition

Let $`E` be an elliptic curve over a scheme $`S`, $`N` a positive integer and
$`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` a homomorphism to the group of $`S`-points of $`E`.
Whether the base change of $`\varphi` along a scheme $`S'` over $`S` is a Drinfeld basis of $`E'[N]`
is a closed condition on $`S'`: there is an ideal sheaf
$`\operatorname{drinfeldBasisLocus}(E, N, \varphi)` on $`S` such that the base change of $`\varphi`
is a Drinfeld basis exactly when $`S' \longrightarrow S` factors through its closed subscheme
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff)}`EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff`).

A Drinfeld basis is a homomorphism whose divisor
$`D = \sum_{a \in (\mathbb{Z}/N\mathbb{Z})^2} [\varphi(a)]` is the closed subscheme $`E[N]`. Both
$`D` and $`E[N]` are finite locally free over $`S` and commute with base change, so the
Drinfeld-basis locus is their equality locus
({name}`AlgebraicGeometry.Scheme.IdealSheafData.equalityLocus`): the intersection of the locus where
the finite locally free family $`D \longrightarrow E` lies in $`E[N]` and the locus where the finite
locally free family $`E[N] \longrightarrow E` lies in $`D`, each cut out by a Weil restriction of a
closed subscheme.

The locus commutes with base change
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.drinfeldBasisLocus_pointsPullback)}`EllipticCurveGeom.drinfeldBasisLocus_pointsPullback`),
is invariant under automorphisms of $`(\mathbb{Z}/N\mathbb{Z})^2`, in particular under
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.drinfeldBasisLocus_comp_mulEquiv)}`EllipticCurveGeom.drinfeldBasisLocus_comp_mulEquiv`),
and over it the base change of $`\varphi` is a Drinfeld basis
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_pointsPullback_baseChange_subschemeι)}`EllipticCurveGeom.isDrinfeldBasis_pointsPullback_baseChange_subschemeι`).
No hypothesis is placed on $`S`, which may be nonreduced, and $`N` need not be invertible on it: the
condition is scheme-theoretic, not a condition on geometric fibres.

Being a Drinfeld basis descends along scheme-theoretically dominant morphisms
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff_of_isSchemeTheoreticallyDominant)}`EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff_of_isSchemeTheoreticallyDominant`),
in particular along flat surjective ones such as fpqc and fppf covers: such a morphism factors
through a closed subscheme only if that subscheme is everything. For flat surjective morphisms the
dominance hypothesis is the instance
{name (scope := "TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant")}`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_flat_of_surjective`,
supplied by importing
{module -checked}`TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant`.

Applied to a universal homomorphism $`(\mathbb{Z}/N\mathbb{Z})^2 \to E_H(H)`, of which every
homomorphism $`(\mathbb{Z}/N\mathbb{Z})^2 \to E_T(T)` is the base change along a unique morphism
$`T \longrightarrow H` (for instance the one given by the pair of universal points over
$`H = E[N] \times_S E[N]`), the universal property says that the $`[\Gamma(N)]`-structures on base
changes of $`E` are the points of the closed subscheme of $`H` cut out by the Drinfeld-basis locus.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.drinfeldBasisLocus`, applied to $`E`,
  $`N` and $`\varphi`: the ideal sheaf on $`S` of the locus over which $`\varphi` is a Drinfeld
  basis of $`E[N]`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff`: the
  universal property of the Drinfeld-basis locus.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_iff_drinfeldBasisLocus_eq_bot`:
  $`\varphi` is a Drinfeld basis exactly when its locus is all of $`S`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.drinfeldBasisLocus_pointsPullback`: the
  locus commutes with base change.
* {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff_of_isSchemeTheoreticallyDominant)}`EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff_of_isSchemeTheoreticallyDominant`:
  being a Drinfeld basis descends along scheme-theoretically dominant, e.g. flat surjective,
  morphisms.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 1.3.7 and 1.6.2 (conditions on finite locally free closed
  subschemes of a curve are closed), §1.10 (the closed subscheme of generators) and §3.1
  ($`[\Gamma(N)]`-structures).
* S. Bosch, W. Lütkebohmert and M. Raynaud, _Néron Models_, §7.6, for Weil restriction.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (N : ℕ) [NeZero N]

/-- The ideal sheaf on {lean}`S` of the *Drinfeld-basis locus* of a homomorphism
$`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` (Katz–Mazur, 1.6.2 and §3.1): a morphism
$`S' \longrightarrow S` factors through its closed subscheme exactly when the base change of
{lean}`φ` is a Drinfeld basis of $`E'[N]`
({forward}`EllipticCurveGeom.isDrinfeldBasis_pointsPullback_iff`). It is the equality locus of the
divisor $`\sum_a [\varphi a]` and $`E[N]`, both finite locally free over {lean}`S`. -/
noncomputable def drinfeldBasisLocus
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    S.IdealSheafData :=
  equalityLocus E.structureMap (E.pointsDivisor φ) (E.torsionι N).left.ker

/-- The Drinfeld-basis locus is the equality locus of $`\sum_a [\varphi a]` and $`E[N]`. -/
theorem drinfeldBasisLocus_def
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E.drinfeldBasisLocus N φ =
      equalityLocus E.structureMap (E.pointsDivisor φ) (E.torsionι N).left.ker :=
  (rfl)

variable {E N} {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier}
  {f : S' ⟶ S}

/-- *The universal property of the Drinfeld-basis locus* (Katz–Mazur, 1.6.2 and §3.1). Let
$`g : E' \longrightarrow E` be a morphism of elliptic curves lying over $`f : S' \longrightarrow S`,
forming a pullback square with the structure morphisms and carrying the zero section of {lean}`E'`
to that of {lean}`E`. Then the base change $`(\mathbb{Z}/N\mathbb{Z})^2 \to E'(S')` of {lean}`φ` is
a Drinfeld basis of $`E'[N]` exactly when {lean}`f` factors through the closed subscheme of
{lean}`E.drinfeldBasisLocus N φ`. -/
theorem isDrinfeldBasis_pointsPullback_iff (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E'.IsDrinfeldBasis N ((pointsPullback hg h0).comp φ) ↔ E.drinfeldBasisLocus N φ ≤ f.ker := by
  rw [isDrinfeldBasis_iff, ← ker_torsionι_left, MonoidHom.coe_comp, pointsDivisor_pointsPullback,
    ker_torsionι_left_of_isPullback _ hg h0, drinfeldBasisLocus,
    equalityLocus_le_ker_iff_of_isPullback _ _ hg]

/-- A homomorphism $`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` is a Drinfeld basis of $`E[N]`
exactly when its Drinfeld-basis locus is all of {lean}`S`. -/
theorem isDrinfeldBasis_iff_drinfeldBasisLocus_eq_bot
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E.IsDrinfeldBasis N φ ↔ E.drinfeldBasisLocus N φ = ⊥ := by
  rw [isDrinfeldBasis_iff, ← ker_torsionι_left, drinfeldBasisLocus, equalityLocus_eq_bot_iff]

/-- *Over the Drinfeld-basis locus, {lean}`φ` is a Drinfeld basis*: the base change of {lean}`φ` to
the closed subscheme of {lean}`E.drinfeldBasisLocus N φ` is a Drinfeld basis. -/
theorem isDrinfeldBasis_pointsPullback_baseChange_subschemeι
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    (E.baseChange (E.drinfeldBasisLocus N φ).subschemeι).IsDrinfeldBasis N
      ((pointsPullback (E.isPullback_baseChange _) (by simp)).comp φ) :=
  (isDrinfeldBasis_pointsPullback_iff _ _ φ).2 (ker_subschemeι _).ge

/-- *The Drinfeld-basis locus is invariant under automorphisms of $`(\mathbb{Z}/N\mathbb{Z})^2`*, in
particular under the right action of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`: reindexing the
points $`\varphi a` does not change their divisor.
-/
@[simp]
theorem drinfeldBasisLocus_comp_mulEquiv
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (σ : Multiplicative (ZMod N × ZMod N) ≃* Multiplicative (ZMod N × ZMod N)) :
    E.drinfeldBasisLocus N (φ.comp ↑σ) = E.drinfeldBasisLocus N φ := by
  rw [drinfeldBasisLocus, drinfeldBasisLocus]
  congr 1
  rw [MonoidHom.coe_comp, MonoidHom.coe_ofClass]
  exact pointsDivisor_comp_equiv φ σ.toEquiv

/-- *The Drinfeld-basis locus commutes with base change.* For a morphism $`g : E' \longrightarrow E`
of elliptic curves forming a pullback square over $`f : S' \longrightarrow S` and carrying the zero
section of {lean}`E'` to that of {lean}`E`, the Drinfeld-basis locus of the base change of {lean}`φ`
is the inverse image along {lean}`f` of the Drinfeld-basis locus of {lean}`φ`. -/
theorem drinfeldBasisLocus_pointsPullback (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E'.drinfeldBasisLocus N ((pointsPullback hg h0).comp φ) =
      (E.drinfeldBasisLocus N φ).comap f := by
  rw [drinfeldBasisLocus, drinfeldBasisLocus, comap_equalityLocus _ _ hg]
  congr 1
  · rw [MonoidHom.coe_comp, pointsDivisor_pointsPullback]
  · exact ker_torsionι_left_of_isPullback _ hg h0

/-- *Drinfeld bases descend along scheme-theoretically dominant morphisms* (Katz–Mazur, §3.1). Let
$`g : E' \longrightarrow E` be a morphism of elliptic curves lying over a scheme-theoretically
dominant $`f : S' \longrightarrow S`, for instance a flat surjective one, forming a pullback square
with the structure morphisms and carrying the zero section of {lean}`E'` to that of {lean}`E`. Then
$`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` is a Drinfeld basis of $`E[N]` exactly when its
base change to {lean}`E'` is a Drinfeld basis of $`E'[N]`. -/
@[simp]
theorem isDrinfeldBasis_pointsPullback_iff_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant f]
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E'.IsDrinfeldBasis N ((pointsPullback hg h0).comp φ) ↔ E.IsDrinfeldBasis N φ := by
  rw [isDrinfeldBasis_pointsPullback_iff, f.ker_eq_bot, le_bot_iff,
    isDrinfeldBasis_iff_drinfeldBasisLocus_eq_bot]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
