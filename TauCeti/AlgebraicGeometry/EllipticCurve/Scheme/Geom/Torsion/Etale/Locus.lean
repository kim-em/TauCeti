/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`n`-torsion of an elliptic curve is étale exactly where $`n` is invertible

Let $`E` be an elliptic curve over a scheme $`S` and $`n` a nonzero integer. The $`n`-torsion
$`E[n]` is finite locally free of rank $`n^2` over $`S`. This file proves that it is étale over $`S`
exactly when $`n` is invertible in every residue field of $`S` (Katz–Mazur 2.3.1).

The invertible direction of
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom_iff)}`etale_torsion_hom_iff`
uses
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom_of_forall_intCast_ne_zero)}`EllipticCurveGeom.etale_torsion_hom_of_forall_intCast_ne_zero`
from {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic`. Over a
residue field of characteristic $`p` dividing $`n`, an elliptic curve has fewer than $`n^2` points
of order dividing $`n`, even over an algebraically closed field: it has at most $`p` points of order
dividing $`p` (Silverman III.6.4). A finite étale scheme over a separably closed field has as many
rational points as its rank ({name}`AlgebraicGeometry.Scheme.Hom.natCard_eq_finrank_of_etale`), so
the base change of $`E[n]` to an algebraic closure of that residue field, of rank $`n^2`, is not
étale, and neither is $`E[n]`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCard_torsion_lt`: over a field in which
  the nonzero integer $`n` vanishes, $`E[n]` has fewer than $`n^2` points with values in the field.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_subscheme_of_ker_torsionι_le`: a flat,
  locally finitely presented closed subscheme of $`E` contained in $`E[n]` is étale over $`S`
  where $`n` is invertible.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom_iff`: for $`n \ne 0`,
  $`E[n]` is étale over $`S` if and only if $`n` is invertible in every residue field of $`S`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.3.1.
* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.6.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Field

variable {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))

/-- *An elliptic curve has fewer than $`n^2` points of order dividing {lean}`n` when {lean}`n`
vanishes in the field.* For an elliptic curve {lean}`E` over a field {lean}`K` and a nonzero integer
{lean}`n` with $`(n : K) = 0`, the {lean}`n`-torsion $`E[n]` has fewer than {lean}`n.natAbs ^ 2`
points with values in $`\operatorname{Spec} K`, although it has rank {lean}`n.natAbs ^ 2` over
$`\operatorname{Spec} K`. -/
theorem natCard_torsion_lt {n : ℤ} (hn : n ≠ 0) (hnK : (n : K) = 0) :
    Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion n).X) < n.natAbs ^ 2 := by
  obtain ⟨W, _, hW⟩ := E.exists_natCard_torsion_eq
  -- the characteristic `p` of `K` is a prime dividing `n`
  have hpn : (ringChar K : ℤ) ∣ n := (CharP.intCast_eq_zero_iff K (ringChar K) n).1 hnK
  have hp : (ringChar K).Prime := by
    refine (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right fun h ↦ hn ?_
    rwa [h, Nat.cast_zero, zero_dvd_iff] at hpn
  have : Fact (ringChar K).Prime := ⟨hp⟩
  rw [hW]
  exact WeierstrassCurve.natCard_torsionBy_lt (ringChar K) W hp hn hpn

end Field

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- A flat, locally finitely presented closed subscheme of {lean}`E` contained in $`E[n]` is étale
over the base when {lean}`n` is invertible in every residue field. Containment is expressed as the
reverse inclusion of ideal sheaves. -/
theorem etale_subscheme_of_ker_torsionι_le (I : E.carrier.IdealSheafData) {n : ℤ}
    [Flat (I.subschemeι ≫ E.structureMap)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap)]
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0) (hle : (E.torsionι n).left.ker ≤ I) :
    Etale (I.subschemeι ≫ E.structureMap) := by
  let j := IsClosedImmersion.lift (E.torsionι n).left I.subschemeι (by simpa using hle)
  have hj : j ≫ (E.torsionι n).left = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have : Etale (E.torsion n).X.hom := E.etale_torsion_hom_of_forall_intCast_ne_zero hn
  have : FormallyUnramified (j ≫ (E.torsionι n).left) := by rw [hj]; infer_instance
  have : FormallyUnramified j := .of_comp j (E.torsionι n).left
  have : FormallyUnramified (I.subschemeι ≫ E.structureMap) := by
    rw [← hj, Category.assoc, torsionι_left_structureMap]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact Etale.of_formallyUnramified_of_flat _

/-- *Criterion for $`E[n]` to be étale* (Katz–Mazur 2.3.1). For an elliptic curve {lean}`E` over a
scheme {lean}`S` and a nonzero integer {lean}`n`, the {lean}`n`-torsion $`E[n]` is étale over
{lean}`S` if and only if {lean}`n` is invertible in every residue field of {lean}`S`. -/
theorem etale_torsion_hom_iff {n : ℤ} (hn : n ≠ 0) :
    Etale (E.torsion n).X.hom ↔ ∀ s : S, (n : S.residueField s) ≠ 0 := by
  refine ⟨fun _ s hns ↦ ?_, E.etale_torsion_hom_of_forall_intCast_ne_zero⟩
  -- the base change `E'` of `E` to an algebraic closure `L` of the residue field at `s`
  let L := AlgebraicClosure (S.residueField s)
  let t := S.fromSpecAlgebraicClosure s
  let E' := E.baseChange t
  have h0 : E'.zero ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _ = t ≫ E.zero := by simp [E']
  -- `E'[n]` is the base change of `E[n]`, so it is finite étale over `Spec L`, of rank `n²`
  have : Etale (E'.torsion n).X.hom :=
    MorphismProperty.of_isPullback (isPullback_torsionMap n (E.isPullback_baseChange t) h0) ‹_›
  have : IsFinite (E'.torsion n).X.hom := E'.isFinite_torsion_hom hn
  obtain ⟨a⟩ : Nonempty (Spec (.of L)) := inferInstance
  have hcard := (E'.torsion n).X.hom.natCard_eq_finrank_of_etale a
  rw [E'.finrank_torsion_hom hn] at hcard
  -- but `n` vanishes in `L`, so `E'[n]` has fewer than `n²` points over `Spec L`
  have hnL : (n : L) = 0 := by
    rw [← map_intCast (algebraMap (S.residueField s) L), hns, map_zero]
  exact (E'.natCard_torsion_lt hn hnL).ne hcard

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
