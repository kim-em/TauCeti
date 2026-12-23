/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Cardinality
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact local annihilation of the Kummer images of an isogeny and its dual

Let $`K` be a finite extension of $`\mathbb{Q}_p` and $`\varphi : E_1 \to E_2` an isogeny of
elliptic curves over $`K`, with dual $`\hat{\varphi}`. The images of the local Kummer maps

$`E_2(K) \to H^1(K, E_1[\varphi])`,   $`E_1(K) \to H^1(K, E_2[\hat{\varphi}])`

are the local conditions of the Selmer groups $`\operatorname{Sel}_{\varphi}` and
$`\operatorname{Sel}_{\hat{\varphi}}`. Under the perfect local Tate pairing
$`H^1(K, E_1[\varphi]) \times H^1(K, E_2[\hat{\varphi}]) \to \mathbb{Z}/\deg \varphi`
({name}`TauCeti.Isogeny.localTateKerWeilPairing`) they are orthogonal
({name}`TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap`). This file shows
that each is the *exact annihilator* of the other: the Kummer image of $`\varphi` is the set of
classes pairing to zero with the Kummer image of $`\hat{\varphi}`. This holds at every place of
residue characteristic $`p`, including when $`p` divides $`\deg \varphi`.

By the counting criterion for perfect pairings into $`\mathbb{Z}/n`
({name}`AddMonoidHom.eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_zmod`),
orthogonality upgrades to exact annihilation once the orders of the two Kummer images multiply to
the order of $`H^1(K, E_1[\varphi])`. With $`n = \deg \varphi`, the image of the Kummer map of
$`\varphi` has order $`[E_2(K) : \varphi E_1(K)]`, and over a nonarchimedean local field

$`[E_2(K) : \varphi E_1(K)] \cdot [E_1(K) : \hat{\varphi} E_2(K)] = \#E_1(K)[\varphi] \cdot \#E_2(K)[\hat{\varphi}] \cdot \#(\mathcal{O}[K] / n \mathcal{O}[K])`

({name (full := TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField)}`index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField`
in the namespace {name}`TauCeti.Isogeny.Hom`), where the last factor is
$`p^{[K : \mathbb{Q}_p] \cdot v_p(n)}`. Tate's local Euler characteristic formula and local duality
give the same value for $`\#H^1(K, E_1[\varphi])` ({name}`TauCeti.Isogeny.natCard_H1_kerCoeff`).

Together with the archimedean case (the archimedean Weil pairing file) and global reciprocity
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity`),
these are the local inputs of Cassels' formula for the ratio of the orders of
$`\operatorname{Sel}_{\varphi}` and $`\operatorname{Sel}_{\hat{\varphi}}`.

## Main results

All in the namespace {name}`TauCeti.Isogeny`:

* {forward (full := TauCeti.Isogeny.natCard_localKummerCondition_mul_dual_eq_natCard_H1)}`natCard_localKummerCondition_mul_dual_eq_natCard_H1`:
  the local conditions of $`\varphi` and $`\hat{\varphi}` have orders multiplying to
  $`\#H^1(K, E_1[\varphi])`.
* {forward (full := TauCeti.Isogeny.localKummerCondition_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype)}`localKummerCondition_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype`:
  the local condition of $`\varphi` is the exact annihilator of that of $`\hat{\varphi}`.
* {forward (full := TauCeti.Isogeny.range_kummerMap_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype)}`range_kummerMap_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype`:
  the same for the Kummer images.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, Theorems 2.1 and 2.8.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

include p

/-- *The local conditions of an isogeny and of its dual have complementary orders*: over a finite
extension {lean}`K` of $`\mathbb{Q}_p`, the local conditions
$`H^1_{\varphi}(K) \subseteq H^1(K, E_1[\varphi])` and
$`H^1_{\hat{\varphi}}(K) \subseteq H^1(K, E_2[\hat{\varphi}])`, the kernels of the maps to
$`H^1(K, E_1)` and $`H^1(K, E_2)`, satisfy

$`\#H^1_{\varphi}(K) \cdot \#H^1_{\hat{\varphi}}(K) = \#H^1(K, E_1[\varphi])`.

The residue characteristic {lean}`p` may divide $`\deg \varphi`. -/
theorem natCard_localKummerCondition_mul_dual_eq_natCard_H1 :
    Nat.card φ.localKummerCondition *
      Nat.card φ.dual.localKummerCondition =
      Nat.card (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) := by
  classical
  have := FinitePadicExtension.charZero K p
  have hn : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.mpr hn
  have h := (ofIsogeny φ
    ).index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField
    (by rwa [degree_ofIsogeny])
  rw [dual_ofIsogeny, degree_ofIsogeny,
    natCard_quotient_span_natCast_eq_pow_finrank_mul_padicValNat K p _ φ.degree_ne_zero] at h
  rw [← φ.range_kummerMap,
    ← φ.dual.range_kummerMap, natCard_range_kummerMap,
    natCard_range_kummerMap, h, φ.natCard_H1_kerCoeff p]

/-- *The local condition of an isogeny is the exact annihilator of that of its dual*: over a finite
extension {lean}`K` of $`\mathbb{Q}_p`, a class in $`H^1(K, E_1[\varphi])` lies in the local
condition of {lean}`φ`, the kernel of the map to $`H^1(K, E_1)`, exactly when its local Tate pairing
with every class in the local condition of $`\hat{\varphi}` vanishes. The residue characteristic
{lean}`p` may divide $`\deg \varphi`. -/
theorem localKummerCondition_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype :
    haveI := FinitePadicExtension.charZero K p
    φ.localKummerCondition =
      ((φ.localTateKerWeilPairing (Nat.cast_ne_zero.mpr φ.degree_ne_zero).isUnit).compl₂
        φ.dual.localKummerCondition.subtype).ker := by
  classical
  have := FinitePadicExtension.charZero K p
  have hn : IsUnit (φ.degree : K) := (Nat.cast_ne_zero.mpr φ.degree_ne_zero).isUnit
  have := hn.neZero_natCast
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero
  have hcard := φ.natCard_localKummerCondition_mul_dual_eq_natCard_H1 p
  have := (ofIsogeny φ.dual).finite_H1_kerCoeff_of_isTopologicallyFinitelyGenerated
    (ofIsogeny_ne_zero φ.dual) (isTopologicallyFinitelyGenerated_absoluteGaloisGroup p K)
  have hkill (Q : (ofIsogeny φ.dual).KerCoeff) : φ.degree • Q = 0 := by
    simpa only [degree_dual] using φ.dual.degree_nsmul_kerCoeff_eq_zero Q
  refine ((φ.localTateKerWeilPairing hn
    ).eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_zmod
    (φ.localTateKerWeilPairing_bijective hn) (nsmul_H1_eq_zero hkill) _ _).mpr ⟨?_, hcard⟩
  intro a ha b hb
  rw [← φ.range_kummerMap] at ha
  rw [← φ.dual.range_kummerMap] at hb
  exact φ.localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap hn ha hb

/-- *The Kummer image of an isogeny is the exact annihilator of that of its dual*: over a finite
extension {lean}`K` of $`\mathbb{Q}_p`, the image of $`E_2(K)` in $`H^1(K, E_1[\varphi])` consists
of the classes whose local Tate pairing with the image of $`E_1(K)` in $`H^1(K, E_2[\hat{\varphi}])`
vanishes. The residue characteristic {lean}`p` may divide $`\deg \varphi`. -/
theorem range_kummerMap_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype [DecidableEq K] :
    haveI := FinitePadicExtension.charZero K p
    letI := (φ.isSeparable_dual_and_self_iff.mpr (Nat.cast_ne_zero.mpr φ.degree_ne_zero)).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr (Nat.cast_ne_zero.mpr φ.degree_ne_zero)).1
    φ.kummerMap.range =
      ((φ.localTateKerWeilPairing (Nat.cast_ne_zero.mpr φ.degree_ne_zero).isUnit).compl₂
        φ.dual.kummerMap.range.subtype).ker := by
  have := FinitePadicExtension.charZero K p
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.mpr (Nat.cast_ne_zero.mpr φ.degree_ne_zero)
  rw [φ.range_kummerMap, φ.dual.range_kummerMap]
  exact φ.localKummerCondition_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype p

end TauCeti.Isogeny
