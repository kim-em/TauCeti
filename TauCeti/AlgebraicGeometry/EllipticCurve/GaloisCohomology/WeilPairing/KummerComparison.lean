/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.KummerComparison
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local

set_option doc.verso true

/-!
# Isogeny Weil cups and multiplication Kummer classes

For an isogeny $`\varphi : E_1 \to E_2` of degree $`n` invertible in the base field, the maps
$`\iota : E_1[\varphi] \to E_1[n]` and $`\pi : E_1[n] \to E_2[\hat{\varphi}]` are adjoint for the
Weil pairings. Hence

$`e_\varphi(a \cup \pi_* b) = e_n(\iota_* a \cup b)`.

On Kummer classes this becomes

$`e_\varphi(\delta_\varphi(Q) \cup \delta_{\hat\varphi}(P)) = e_n(\delta_n(\hat\varphi(Q)) \cup \delta_n(P))`.

The same identity holds after the local invariant over a nonarchimedean local field,
including at primes dividing $`n`. Thus orthogonality of multiplication Kummer images suffices
for orthogonality of the isogeny and dual-isogeny Kummer images. These comparison identities
do not themselves assert orthogonality.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.8 and X.4.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, §2.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
  [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))

variable [DecidableEq K]

/-- The cup product of the isogeny and dual-isogeny Kummer classes is computed by the
multiplication-by-degree Kummer classes of $`\hat{\varphi} Q` and {lean}`P`. -/
theorem kerH1WeilPairing_kummerMap (Q : W₂.toAffine.Point) (P : W₁.toAffine.Point) :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    φ.kerH1WeilPairing hn (φ.kummerMap Q) (φ.dual.kummerMap P) =
      W₁.torsionH1WeilPairing φ.degree hn
        (W₁.kummerMap φ.degree hn ((ofIsogeny φ.dual).pointMap Q))
        (W₁.kummerMap φ.degree hn P) := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  rw [← φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap hn,
    kerH1WeilPairing_explicitCoeff1_torsionCoeffToDualKerCoeff,
    explicitCoeff1_kerCoeffToTorsionCoeff_kummerMap]

section Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))

variable [DecidableEq K]

/-- Local pairing of the two isogeny Kummer images reduces to local pairing of
multiplication-by-degree Kummer images. -/
theorem localTateKerWeilPairing_kummerMap (Q : W₂.toAffine.Point) (P : W₁.toAffine.Point) :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    φ.localTateKerWeilPairing hn (φ.kummerMap Q) (φ.dual.kummerMap P) =
      W₁.localTateWeilPairing φ.degree hn
        (W₁.kummerMap φ.degree hn ((ofIsogeny φ.dual).pointMap Q))
        (W₁.kummerMap φ.degree hn P) := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  simp only [localTateKerWeilPairing_apply, localTateWeilPairing_apply,
    kerH1WeilPairing_kummerMap]

end Local

end TauCeti.Isogeny
