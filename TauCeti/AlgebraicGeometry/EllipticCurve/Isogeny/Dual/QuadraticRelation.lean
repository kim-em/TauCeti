/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
-- Proof-only: the dual isogeny, with `φ̂ ∘ φ = [deg φ]` on points.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: the action of a morphism on points as an additive homomorphism.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogenies and quadratic relations of a field endomorphism

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`F`, and let $`\sigma`
be an $`F`-algebra endomorphism of an extension $`K` of $`F`, acting on the points of both curves
over $`K`. Suppose that $`\sigma` satisfies a quadratic relation
$`\sigma(\sigma(P)) = a_1 \cdot \sigma(P) - q \cdot P` at a point $`P` of $`W_1(K)`, and
$`\sigma(\sigma(Q)) = a_2 \cdot \sigma(Q) - q \cdot Q` at its image $`Q = \varphi P`. Since
$`\varphi` is defined over $`F`, it commutes with $`\sigma`, so applying $`\varphi` to the first
relation and comparing with the second gives $`(a_1 - a_2) \cdot Q = 0`. Applying the dual isogeny,
$`\hat{\varphi} \circ \varphi = [\deg \varphi]`, then shows that $`\deg \varphi \cdot (a_1 - a_2)`
kills $`P`.

For a Frobenius element the coefficients are the Frobenius traces of the two curves, and a point
$`P` of large prime order then forces the traces to agree
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny")}`TauCeti.Isogeny.frobeniusTrace_reduction_eq`).

## Main results

* {forward}`TauCeti.Isogeny.degree_mul_sub_zsmul_eq_zero`: $`\deg \varphi \cdot (a_1 - a_2)` kills
  $`P`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.1 and V.2.3.1.
-/

public section

open WeierstrassCurve

namespace TauCeti.Isogeny

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- *Isogenies compare quadratic relations of an endomorphism of the field.* Let
$`\varphi : W_1 \to W_2` be an isogeny over {lean}`F`, let {lean}`σ` be an {lean}`F`-algebra
endomorphism of an extension {lean}`K` of {lean}`F`, and let $`Q = \varphi P` for a point {lean}`P`
of $`W_1(K)`. If $`\sigma(\sigma(P)) = a_1 \cdot \sigma(P) - q \cdot P` and
$`\sigma(\sigma(Q)) = a_2 \cdot \sigma(Q) - q \cdot Q`, then $`\deg \varphi \cdot (a_1 - a_2)` kills
{lean}`P`. Applied to a Frobenius element, whose quadratic relations have the Frobenius traces as
coefficients, this compares the traces of isogenous curves.
-/
theorem degree_mul_sub_zsmul_eq_zero (φ : Isogeny W₁ W₂) {σ : K →ₐ[F] K} {a₁ a₂ : ℤ} {q : ℕ}
    {P : (W₁⁄K).toAffine.Point} {Q : (W₂⁄K).toAffine.Point}
    (hQ : ((Hom.ofIsogeny φ).map (algebraMap F K)).pointMap P = Q)
    (h₁ : Affine.Point.map σ (Affine.Point.map σ P) = a₁ • Affine.Point.map σ P - q • P)
    (h₂ : Affine.Point.map σ (Affine.Point.map σ Q) = a₂ • Affine.Point.map σ Q - q • Q) :
    ((φ.degree : ℤ) * (a₁ - a₂)) • P = 0 := by
  -- `φ` and its dual, as maps between the points of `W₁⁄K` and `W₂⁄K`
  set f := (Hom.ofIsogeny φ).map (algebraMap F K)
  let g : (W₁⁄K).toAffine.Point →+ (W₂⁄K).toAffine.Point := f.pointMapHom
  let g' : (W₂⁄K).toAffine.Point →+ (W₁⁄K).toAffine.Point := f.dual.pointMapHom
  have hgP : g P = Q := (Hom.pointMapHom_apply f P).trans hQ
  have hg' (R : (W₁⁄K).toAffine.Point) : g' (g R) = φ.degree • R := by
    have hd := f.dual_pointMap_pointMap R
    rw [Hom.degree_map, Hom.degree_ofIsogeny] at hd
    exact (Hom.pointMapHom_apply f.dual _).trans
      ((congrArg f.dual.pointMap (Hom.pointMapHom_apply f R)).trans hd)
  -- `φ` is defined over `F`, so it commutes with `σ`
  have hg (R : (W₁⁄K).toAffine.Point) : g (Affine.Point.map σ R) = Affine.Point.map σ (g R) :=
    (Hom.pointMapHom_apply f _).trans
      ((Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny φ) σ R).trans
        (congrArg _ (Hom.pointMapHom_apply f R).symm))
  -- applying `φ` to the relation at `P` gives the relation at `Q` with `a₁` in place of `a₂`
  have hQ₀ : (a₁ - a₂) • Q = 0 := by
    apply Affine.Point.map_injective σ
    have e₁ := congrArg g h₁
    rw [hg, hg, map_sub, map_zsmul, map_nsmul, hg, hgP, h₂] at e₁
    rw [map_zsmul, _root_.map_zero, sub_zsmul, ← sub_eq_add_neg, sub_eq_zero]
    exact (sub_left_inj.mp e₁).symm
  -- so `deg φ · (a₁ - a₂)` kills `P`, through the dual of `φ`
  have hd := hg' ((a₁ - a₂) • P)
  rw [map_zsmul, hgP, hQ₀, _root_.map_zero, ← natCast_zsmul, smul_smul] at hd
  exact hd.symm

end TauCeti.Isogeny

end
