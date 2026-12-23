/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.KummerComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonality of the isogeny Kummer images and unramified cohomology

For an isogeny $`\varphi : E_1 \to E_2` of degree $`n` invertible in the field $`K`, the Kummer
images of $`E_2(K)` in $`H^1(K, E_1[\varphi])` and of $`E_1(K)` in $`H^1(K, E_2[\hat{\varphi}])` are
orthogonal under the isogeny Weil cup product. The vanishing holds in $`H^2(K, \mu_n)` over any
field, before applying a local Brauer invariant. Consequently the images are orthogonal under local
Tate duality over a nonarchimedean local field, including at places dividing $`n`.

The kernels of the maps to point-coefficient cohomology satisfy the same vanishing
({forward (full := TauCeti.Isogeny.kerH1WeilPairing_eq_zero_of_mem_localKummerCondition)}`kerH1WeilPairing_eq_zero_of_mem_localKummerCondition`).
These kernels define the Selmer local conditions, so the result applies over both finite and
infinite completions of a number field. For global classes satisfying the Selmer local conditions
over an extension $`L/K` in which the degree is invertible, the Brauer-valued cup product of their
restrictions, for the base change of $`\varphi` and its dual, vanishes
({forward (full := TauCeti.Isogeny.kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero)}`kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero`).
Over a nonarchimedean local field $`K` in which $`m`, respectively $`\deg \varphi`, is invertible
(though it need not be prime to the residue characteristic), the unramified subgroups
{name}`WeierstrassCurve.unramifiedTorsionCohomology` (of $`W` at $`m`) and
{name}`TauCeti.Isogeny.unramifiedKerCohomology` (of $`\varphi` and of its dual) are likewise
orthogonal under both the Weil cup product and local Tate duality
({forward}`WeierstrassCurve.torsionH1WeilPairing_eq_zero_of_mem_unramifiedTorsionCohomology`,
{forward}`WeierstrassCurve.localTateWeilPairing_eq_zero_of_mem_unramifiedTorsionCohomology`,
{forward}`TauCeti.Isogeny.kerH1WeilPairing_eq_zero_of_mem_unramifiedKerCohomology`, and
{forward}`TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_unramifiedKerCohomology`), since
$`H^2(G_K / I_K, \mu_n^{I_K})` vanishes
({name}`AddMonoidHom.explicitCup11_eq_zero_of_mem_unramifiedH1`). Orthogonality is the input needed
to identify the two local conditions as exact annihilators; equality with the annihilators
additionally requires an order calculation.

The Kummer proof uses the adjoint inclusion $`E_1[\varphi] \to E_1[n]` and projection
$`E_1[n] \to E_2[\hat{\varphi}]` to reduce the cup product to the multiplication-by-$`n` Kummer
images, whose isotropy is proved in
{name}`WeierstrassCurve.torsionH1WeilPairing_kummerMap_kummerMap_eq_zero`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, §§2–3.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

section Unramified

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
  {m : ℕ} (hm : IsUnit (m : K))

/-- *Unramified {lean}`m`-torsion cohomology is isotropic for the Weil cup product* over any
nonarchimedean local field in which {lean}`m` is invertible; no good-reduction hypothesis is
required and the residue characteristic may divide {lean}`m`. -/
theorem torsionH1WeilPairing_eq_zero_of_mem_unramifiedTorsionCohomology
    {a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)}
    (ha : a ∈ W.unramifiedTorsionCohomology m) (hb : b ∈ W.unramifiedTorsionCohomology m) :
    W.torsionH1WeilPairing m hm a b = 0 := by
  have := hm.neZero_natCast
  rw [unramifiedTorsionCohomology_eq_unramifiedH1] at ha hb
  rw [W.torsionH1WeilPairing_eq_explicitCup11 m hm]
  exact (W.torsionCoeffWeilPairing m hm).explicitCup11_eq_zero_of_mem_unramifiedH1
    continuous_of_discreteTopology (W.torsionCoeffWeilPairing_smul m hm) ha hb

end Unramified

section UnramifiedLocalTate

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
  {m : ℕ} (hm : IsUnit (m : K))

/-- *Unramified {lean}`m`-torsion cohomology is isotropic for the local Tate pairing* over any
nonarchimedean local field in which {lean}`m` is invertible; no good-reduction hypothesis is
required and the residue characteristic may divide {lean}`m`. -/
theorem localTateWeilPairing_eq_zero_of_mem_unramifiedTorsionCohomology
    {a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)}
    (ha : a ∈ W.unramifiedTorsionCohomology m) (hb : b ∈ W.unramifiedTorsionCohomology m) :
    W.localTateWeilPairing m hm a b = 0 := by
  rw [localTateWeilPairing_apply,
    W.torsionH1WeilPairing_eq_zero_of_mem_unramifiedTorsionCohomology hm ha hb, map_zero]

end UnramifiedLocalTate

end WeierstrassCurve

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology
open Hom (ofIsogeny)

section Kummer

variable {K : Type*} [Field K] [DecidableEq K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))

/-- The Kummer images of an isogeny and its dual are orthogonal for the Weil cup product.
The vanishing holds over every field in which the degree is invertible. -/
-- Apply before the simplifier unfolds the Kummer maps into connecting maps.
@[simp↓]
theorem kerH1WeilPairing_kummerMap_kummerMap_eq_zero
    (Q : W₂.toAffine.Point) (P : W₁.toAffine.Point) :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    φ.kerH1WeilPairing hn (φ.kummerMap Q) (φ.dual.kummerMap P) = 0 := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  rw [φ.kerH1WeilPairing_kummerMap hn]
  exact W₁.torsionH1WeilPairing_kummerMap_kummerMap_eq_zero φ.degree hn _ _

/-- The Weil cup product vanishes on the two Kummer subgroups, without a choice of
representing rational points. -/
theorem kerH1WeilPairing_eq_zero_of_mem_range_kummerMap
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff} :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    a ∈ φ.kummerMap.range → b ∈ φ.dual.kummerMap.range → φ.kerH1WeilPairing hn a b = 0 := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  rintro ⟨Q, rfl⟩ ⟨P, rfl⟩
  exact φ.kerH1WeilPairing_kummerMap_kummerMap_eq_zero hn Q P

omit [DecidableEq K] in
/-- The kernels defining the isogeny and dual-isogeny Selmer local conditions are orthogonal.
A class whose image in the point-coefficient cohomology vanishes pairs trivially with every
such class for the dual isogeny. -/
theorem kerH1WeilPairing_eq_zero_of_mem_localKummerCondition
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ φ.localKummerCondition)
    (hb : b ∈ φ.dual.localKummerCondition) :
    φ.kerH1WeilPairing hn a b = 0 := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  rw [← range_kummerMap] at ha hb
  exact φ.kerH1WeilPairing_eq_zero_of_mem_range_kummerMap hn ha hb

end Kummer

section Restriction

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *The Selmer local conditions are orthogonal after restriction.* Let $`L/K` be any extension in
which the degree of {lean}`φ` is invertible. If the images of $`a \in H^1(K, E_1[\varphi])` and
$`b \in H^1(K, E_2[\hat{\varphi}])` in $`H^1(L, E_1)` and $`H^1(L, E_2)` are trivial, then the
Brauer-valued isogeny Weil cup of their restrictions, for the base change of {lean}`φ` and its dual,
vanishes. -/
theorem kerWeilBrauerPairing_kerRes_dualKerRes_eq_zero
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    {L : Type*} [Field L] [Algebra K L] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (hnL : IsUnit ((φ.baseChange L).degree : L))
    (ha : W₁.pointRes τ
      (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0)
    (hb : W₂.pointRes τ
      (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology b) = 0) :
    (φ.baseChange L).kerWeilBrauerPairing hnL (φ.kerRes τ a) (φ.dualKerRes τ b) = 0 := by
  refine ((φ.baseChange L).kerWeilBrauerPairing_eq_zero_iff hnL _ _).2
    ((φ.baseChange L).kerH1WeilPairing_eq_zero_of_mem_localKummerCondition hnL ?_ ?_)
  · rw [mem_localKummerCondition_iff, ← pointRes_kerCoeffIncl, ha]
  · rw [mem_localKummerCondition_iff, ← pointRes_dualKerCoeffIncl, hb]

end Restriction

section Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))

/-- The local Tate pairing of the Kummer classes for an isogeny and its dual vanishes,
with no restriction on the residue characteristic. -/
-- Apply before the local invariant and the Kummer maps are simplified separately.
@[simp↓]
theorem localTateKerWeilPairing_kummerMap_kummerMap_eq_zero
    (Q : W₂.toAffine.Point) (P : W₁.toAffine.Point) :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    φ.localTateKerWeilPairing hn (φ.kummerMap Q) (φ.dual.kummerMap P) = 0 := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  simp only [localTateKerWeilPairing_apply, kerH1WeilPairing_kummerMap_kummerMap_eq_zero,
    map_zero]

/-- The two local Kummer subgroups are orthogonal under local Tate duality, including at
places dividing the degree of the isogeny. -/
theorem localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff} :
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
    letI := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
    a ∈ φ.kummerMap.range → b ∈ φ.dual.kummerMap.range →
      φ.localTateKerWeilPairing hn a b = 0 := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).2
  have := (φ.isSeparable_dual_and_self_iff.mpr hn.ne_zero).1
  intro ha hb
  simp only [localTateKerWeilPairing_apply,
    φ.kerH1WeilPairing_eq_zero_of_mem_range_kummerMap hn ha hb, map_zero]

end Local

section Unramified

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *Unramified classes of {lean}`φ` and $`\hat{\varphi}` are orthogonal for the isogeny Weil cup
product.* Only invertibility of $`\deg \varphi` in {lean}`K` is needed; {lean}`K` may divide
$`\deg \varphi` in residue characteristic and no good-reduction hypothesis is required. -/
theorem kerH1WeilPairing_eq_zero_of_mem_unramifiedKerCohomology (hn : IsUnit (φ.degree : K))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ φ.unramifiedKerCohomology) (hb : b ∈ φ.dual.unramifiedKerCohomology) :
    φ.kerH1WeilPairing hn a b = 0 := by
  have := hn.neZero_natCast
  rw [unramifiedKerCohomology_eq_unramifiedH1] at ha hb
  rw [φ.kerH1WeilPairing_eq_explicitCup11 hn]
  exact (φ.kerCoeffWeilPairing hn).explicitCup11_eq_zero_of_mem_unramifiedH1
    continuous_of_discreteTopology (φ.kerCoeffWeilPairing_smul hn) ha hb

end Unramified

section UnramifiedLocalTate

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *Unramified classes of {lean}`φ` and $`\hat{\varphi}` are orthogonal under local Tate duality.*
Only invertibility of $`\deg \varphi` in {lean}`K` is needed; {lean}`K` may divide $`\deg \varphi`
in residue characteristic and no good-reduction hypothesis is required. -/
theorem localTateKerWeilPairing_eq_zero_of_mem_unramifiedKerCohomology
    (hn : IsUnit (φ.degree : K))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ φ.unramifiedKerCohomology) (hb : b ∈ φ.dual.unramifiedKerCohomology) :
    φ.localTateKerWeilPairing hn a b = 0 := by
  rw [localTateKerWeilPairing_apply,
    φ.kerH1WeilPairing_eq_zero_of_mem_unramifiedKerCohomology hn ha hb, map_zero]

end UnramifiedLocalTate

end TauCeti.Isogeny
