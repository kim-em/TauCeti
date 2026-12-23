/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod $`n` Galois representation of a Weierstrass curve

Let $`W` be a Weierstrass curve over a field $`F`, let $`K` be an extension of $`F` and let $`n` be
a natural number. An $`F`-automorphism $`\sigma` of $`K` acts on the points of $`W` over $`K` by
applying $`\sigma` to their coordinates ({name}`WeierstrassCurve.torsionGaloisAction`), by group
automorphisms, so it preserves the subgroup $`E[n] = E(K)[n]` of points killed by $`n`. That
subgroup is a {forward_lean}`ZMod n`-module ({name}`TauCeti.Isogeny.pointTorsionModule`), and an
additive map between {forward_lean}`ZMod n`-modules is automatically {forward_lean}`ZMod n`-linear.
This file packages the action as a linear representation

$`\rho_{E,n} : (K \simeq_{\mathrm{alg}[F]} K) \to \operatorname{End}_{\operatorname{ZMod}(n)}(E[n])`,

basis-free, on $`E[n]` itself. For $`K` an algebraic closure of $`\mathbb{Q}` and $`n = \mathcal{l}`
prime it is the residual representation $`E[\mathcal{l}]` whose irreducibility is the hypothesis of
level lowering and of the comparison theorems of Kraus and Bennett–Siksek. When $`W` is elliptic,
over a separably closed $`K` in which $`n` is invertible, $`E[n]` is free of rank two over
{forward_lean}`ZMod n` ({name}`WeierstrassCurve.finrank_torsionBy`), so for $`n > 1` this is a
two-dimensional representation.

The representation is the mod $`n` counterpart of the $`\mathcal{l}`-adic representation
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois")}`WeierstrassCurve.tateModuleGaloisRepresentation`
on the Tate module. The coefficient module
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients")}`WeierstrassCurve.TorsionCoeff`
of Galois cohomology carries the same action of the absolute Galois group on the points over a
separable closure, as a discrete module; here $`K` is any extension of $`F`, such as an algebraic
closure, and the action is read as a linear representation.

## Main definitions

* {forward}`WeierstrassCurve.torsionGaloisRepresentation`: the representation of
  $`K \simeq_{\mathrm{alg}[F]} K` on $`E(K)[n]`.

## Main results

* {forward}`WeierstrassCurve.coe_torsionGaloisRepresentation_apply`: the representation applies the
  automorphism to the coordinates of a torsion point.
* {forward}`WeierstrassCurve.torsionGaloisRepresentation_eq_one_iff`: an automorphism acts trivially
  on $`E[n]` exactly when it fixes every point killed by $`n`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.7.
* J.-P. Serre, _Propriétés galoisiennes des points d'ordre fini des courbes elliptiques_, Invent.
  Math. 15 (1972), 259–331, §1.
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F : Type*} (K : Type*) [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) (n : ℕ)

/-- *The mod {lean}`n` Galois representation* of {lean}`W` over {lean}`K`: an {lean}`F`-automorphism
$`\sigma` of {lean}`K` acts on the {lean}`ZMod n`-module $`E(K)[n]` of points of {lean}`W` over
{lean}`K` killed by {lean}`n`, by applying $`\sigma` to their coordinates. -/
noncomputable def torsionGaloisRepresentation :
    Representation (ZMod n) (K ≃ₐ[F] K) (AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) where
  toFun σ := (Multiplicative.toAdd (W.torsionGaloisAction n σ)).toAddMonoidHom.toZModLinearMap n
  map_one' := LinearMap.ext fun P ↦ Subtype.ext <| by simp
  map_mul' σ τ := LinearMap.ext fun P ↦ Subtype.ext <| by simp

variable {K W n}

/-- The representation is the torsion Galois action {name}`WeierstrassCurve.torsionGaloisAction`,
read as a {lean}`ZMod n`-linear map. -/
theorem torsionGaloisRepresentation_apply (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) :
    W.torsionGaloisRepresentation K n σ P = Multiplicative.toAdd (W.torsionGaloisAction n σ) P :=
  (rfl)

/-- *The representation acts on coordinates*: {lean}`σ` sends a torsion point {lean}`P` to the point
obtained by applying {lean}`σ` to the coordinates of {lean}`P`. -/
@[simp]
theorem coe_torsionGaloisRepresentation_apply (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) :
    (W.torsionGaloisRepresentation K n σ P : (W⁄K).toAffine.Point) =
      Affine.Point.map σ.toAlgHom (P : (W⁄K).toAffine.Point) := by
  rw [torsionGaloisRepresentation_apply, torsionGaloisAction_apply_coe, pointGaloisAction_apply]

/-- *The kernel of the representation*: an automorphism {lean}`σ` acts trivially on $`E(K)[n]`
exactly when it fixes every point of {lean}`W` over {lean}`K` killed by {lean}`n`. -/
theorem torsionGaloisRepresentation_eq_one_iff {σ : K ≃ₐ[F] K} :
    W.torsionGaloisRepresentation K n σ = 1 ↔
      ∀ P : (W⁄K).toAffine.Point, n • P = 0 → Affine.Point.map σ.toAlgHom P = P := by
  refine ⟨fun h P hP ↦ ?_, fun h ↦ LinearMap.ext fun P ↦ Subtype.ext ?_⟩
  · have := congrArg Subtype.val
      (LinearMap.congr_fun h ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩)
    rwa [coe_torsionGaloisRepresentation_apply] at this
  · rw [coe_torsionGaloisRepresentation_apply, one_apply_eq_self]
    exact h P (AddSubgroup.torsionBy.nsmul_iff.mp P.property)

end WeierstrassCurve
