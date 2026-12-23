/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Pencil
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of Frobenius over a separably closed extension

Let $`W` be an elliptic curve over a finite field $`\mathbb{F}_q` and $`\pi` its Frobenius over an
extension $`K`. This file proves that $`\deg (id - \pi)` over $`K` is $`\#E(\mathbb{F}_q)`, the
point count of $`W` over its own base, and hence, when $`K` is separably closed, that the degree of
the Frobenius pencil $`r \pi - s` is the quadratic form $`q r^2 - a_q r s + s^2` whose middle
coefficient is the Frobenius trace $`a_q = q + 1 - \#E(\mathbb{F}_q)`. As $`r \pi - 1` is then
separable, its kernel, the set of points fixed by $`r \pi`, has $`q r^2 - a_q r + 1` elements.

## Main results

* {forward}`TauCeti.Isogeny.Hom.degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount`:
  $`\deg (id - \pi) = \#E(\mathbb{F}_q)` over an extension.
* {forward}`TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace`:
  the degree of $`r \pi - s` is the quadratic form $`q r^2 - a_q r s + s^2`.
* {forward}`TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_one`: over a
  separably closed extension, $`\deg (r \pi - 1) = q r^2 - a_q r + 1`.
* {forward}`TauCeti.Isogeny.Hom.ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius`: over a
  separably closed extension, $`\#\{P \mid r \cdot \pi(P) = P\} = q r^2 - a_q r + 1`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.4.10, V.1.1 and
  V.2.3.

## Provenance

The AINTLIB HasseWeil project (Chris Birkbeck, Apache-2.0) at commit
c3415f32a313e19ace43e05479aeaa0d56ca287a has the corresponding count for its own model of isogenies,
the source's lemma that the degree of one minus the base-changed Frobenius is the point count in the
source file HasseWeil/HasseBound/WeilPairing/Scaling/OneSubTransport.lean. Nothing is taken from the
source: the statements here are about TauCeti's morphisms of elliptic curves and their degrees.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- The degree of $`1 - \pi` computed over the presentation {lean}`W.map (algebraMap F K)` of the
base change, with $`\pi` as the {name}`Isogeny.map` of the Frobenius of {lean}`W`, equals the degree
over {lean}`W⁄K` with $`\pi = \operatorname{baseChangeFrobenius}(K, W)`: the two curves agree by
unfolding {name}`WeierstrassCurve.baseChange`. -/
private theorem degree_one_sub_ofIsogeny_map_frobeniusIsogeny :
    (1 - ofIsogeny ((frobeniusIsogeny W).map (algebraMap F K))).degree =
      (1 - ofIsogeny (baseChangeFrobenius K W)).degree := by
  rw [baseChangeFrobenius_def]
  rfl

/-- *$`\deg (id - \pi) = \#E(\mathbb{F}_q)`*: over an extension of the finite base, the degree of
$`id - \pi` is the number of rational points of {lean}`W`, the point at infinity included. Here
$`\pi` is the base-changed Frobenius endomorphism of {lean}`W⁄K`; compare
{name}`TauCeti.Isogeny.degree_oneSubFrobeniusIsogeny_eq_pointCount`, the same count for $`1 - \pi_q`
as an isogeny of {lean}`W` over $`\mathbb{F}_q` itself. -/
theorem degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount :
    (id (W⁄K).toAffine - ofIsogeny (baseChangeFrobenius K W)).degree = W.pointCount := by
  rw [← one_def, ← degree_oneSubFrobeniusIsogeny_eq_pointCount W, ← degree_ofIsogeny,
    ofIsogeny_oneSubFrobeniusIsogeny, ← degree_map _ (algebraMap F K), map_sub, map_one,
    ofIsogeny_map]
  exact (degree_one_sub_ofIsogeny_map_frobeniusIsogeny (K := K) W).symm

/-- *The middle coefficient of the Frobenius pencil's degree form is the Frobenius trace.* Over a
separably closed extension, $`\deg (r \pi - s) = q r^2 - a_q r s + s^2`. Compare
{name}`degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id`, which has
$`q + 1 - \deg (id - \pi)` in place of $`a_q`. -/
theorem degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace [IsSepClosed K]
    (r s : ℤ) :
    ((r • ofIsogeny (baseChangeFrobenius K W) - s • id (W⁄K).toAffine).degree : ℤ) =
      (Nat.card F : ℤ) * r ^ 2 - W.frobeniusTrace * (r * s) + s ^ 2 := by
  rw [degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id W r s,
    degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount, WeierstrassCurve.frobeniusTrace_def]

/-- The Frobenius pencil $`r \pi - 1` is nonzero: it pulls the invariant differential back to its
negative. -/
theorem zsmul_ofIsogeny_baseChangeFrobenius_sub_one_ne_zero (r : ℤ) :
    r • ofIsogeny (baseChangeFrobenius K W) - 1 ≠ 0 := by
  rw [one_def, ← one_zsmul (id (W⁄K).toAffine)]
  exact zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_ne_zero W r 1 (by simp)

/-- *The degree of $`r \pi - 1`*: over a separably closed extension,
$`\deg (r \pi - 1) = q r^2 - a_q r + 1`. -/
theorem degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_one [IsSepClosed K] (r : ℤ) :
    ((r • ofIsogeny (baseChangeFrobenius K W) - 1).degree : ℤ) =
      Nat.card F * r ^ 2 - W.frobeniusTrace * r + 1 := by
  rw [one_def, ← one_zsmul (id (W⁄K).toAffine),
    degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace, mul_one, one_pow]

/-- *The points fixed by $`r \pi` over a separably closed extension* number
$`q r^2 - a_q r + 1`, the degree of the separable endomorphism $`r \pi - 1` (Silverman V.2.3). -/
theorem ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius [DecidableEq K] [IsSepClosed K]
    (r : ℤ) :
    ({P : (W⁄K).toAffine.Point |
      (r • ofIsogeny (baseChangeFrobenius K W)).pointMap P = P}.ncard : ℤ) =
      Nat.card F * r ^ 2 - W.frobeniusTrace * r + 1 := by
  have h := zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_ne_zero (K := K) W r 1 (by simp)
  have := (isSeparable_toIsogeny_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_iff W r 1 h).mpr
    (by simp)
  rw [setOf_pointMap_eq_self', ← degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_one (K := K),
    one_def, ← one_zsmul (id (W⁄K).toAffine), ncard_setOf_pointMap_eq h]

end TauCeti.Isogeny.Hom

end
